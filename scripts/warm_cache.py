#!/usr/bin/env python3
"""Bind a checkout's Lake packages to the estate's warm Mathlib generation.

Why this exists. A CI job that seeds Mathlib with `lake exe cache get` has to
download and unpack the library every run. Measured on run 43547320929 of this
repository: that step ran 02:43:11 -> 03:27:31, 44m20s, and was cut by the job's
45-minute ceiling, which cancelled the job and skipped every step after it —
including the axiom gate itself. The corpus was never checked, and the run
concluded `cancelled` for the fourth time in a row.

The estate does not have that problem, because it already keeps one built
Mathlib per revision in a machine-wide cache (`~/.lean-cache/mathlib/<rev>/`)
and every lane reaches it by symlinking the whole package directory, per
`~/.claude/contracts/mathlib-warm-cache.json` (`lean_path_layout`: "repos
symlink the whole PACKAGE DIR ... and let Lake derive LEAN_PATH"). Measured
2026-11-14 in a clean-room CI-style checkout (a `git archive` of HEAD, no
`.lake`, 18-core host): with those symlinks in place, `lake build Economy`
completed 3284 jobs in 123.64s, rc 0, with no download at all.

So this script does the linking and nothing else, under three rules:

  * It only ever CREATES a link where the destination is absent or an empty
    directory. It never deletes, never empties, and never writes through a
    symlink it did not just make — a `rm -rf` or a tar extract aimed at a
    package dir lands in the shared generation and corrupts every other build
    on the host (that vector is `leanprover/lean-action`'s `use-github-cache`,
    measured on awkronos/jill).
  * A package already symlinked somewhere else is reported as DRIFT and is not
    touched. Building against a generation the manifest does not name would
    produce a verdict about the wrong library, and the fallback fetch is
    refused too, because it would write through that link.
  * A generation that is absent or unverified is reported, not silently built.
    The contract's fail-closed rule is that a stale or missing warm cache is a
    finding; a from-source Mathlib build is hours, and it is what turns a job
    into a cancellation.

Exit codes: 0 the corpus can be built (every package resolved, after --apply),
1 refused or not ready (no manifest, no usable generation, a package is
missing, drifted or cold; caller must not build), 2 the --json report could
not be written.

Usage:
    python3 scripts/warm_cache.py --plan            # read-only report
    python3 scripts/warm_cache.py --apply           # create the links
    python3 scripts/warm_cache.py --apply --json /tmp/warm.json
"""

from __future__ import annotations

import argparse
import json
import os
import sys
import tempfile

#: Manifest name -> the name the cache generation may use on a case-insensitive
#: volume. Resolved by lookup, never assumed; see `match_package`.
CACHE_SUBDIR = os.path.join("mathlib")
#: A package dir counts as warm only if this lives under it and is non-empty:
#: it is the entry suffix the contract names for a raw-`lean` consumer.
OLEAN_SUFFIX = os.path.join(".lake", "build", "lib", "lean")

#: Root search order, from the contract's `cache_root_accessor`: an explicit
#: override, then the CI root, then the dev root. `~/.lean-cache-ci` is itself a
#: link to the shared store on this host, which is why both are listed.
ROOT_ENV = "KAGAMI_LEAN_CACHE_ROOT"
ROOT_CANDIDATES = (
    os.path.expanduser("~/.lean-cache-ci"),
    os.path.expanduser("~/.lean-cache"),
)

#: Only these per-package states are non-blocking in plan mode; apply mode
#: requires every package to end in `"linked"`. Any other (or unknown) state
#: fails closed as blocking.
PLAN_READY_STATES = frozenset(("linked", "missing", "empty"))
APPLY_READY_STATES = frozenset(("linked",))


class WarmRefused(RuntimeError):
    """The warm generation cannot serve this checkout. Never repaired by force."""


def repo_root(default=None):
    if default is not None:
        if not isinstance(default, str) or not default.strip() or "\x00" in default:
            raise WarmRefused("invalid checkout root path: %r" % (default,))
        here = default
    else:
        here = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    return os.path.abspath(os.path.expanduser(here))


def _valid_segment(seg):
    """True when `seg` is a single safe path component (not '.', '..', or a path)."""
    if not isinstance(seg, str):
        return False
    if not seg or seg != seg.strip() or seg in (".", ".."):
        return False
    return "/" not in seg and "\\" not in seg and "\x00" not in seg


def manifest_packages(root):
    """[(name, full_rev)] from lake-manifest.json, manifest order."""
    path = os.path.join(root, "lake-manifest.json")
    if not os.path.isfile(path):
        raise WarmRefused("lake-manifest.json is missing from %s" % root)
    try:
        with open(path, "r", encoding="utf-8") as fh:
            data = json.load(fh)
    except (OSError, ValueError) as exc:
        raise WarmRefused("lake-manifest.json unreadable: %s" % exc)
    if not isinstance(data, dict):
        raise WarmRefused("lake-manifest.json root must be a JSON object")
    raw_packages = data.get("packages")
    if raw_packages is None:
        raw_packages = []
    elif not isinstance(raw_packages, list):
        raise WarmRefused("lake-manifest.json 'packages' must be a list")
    out = []
    seen_names = set()
    for pkg in raw_packages:
        if not isinstance(pkg, dict):
            raise WarmRefused("lake-manifest.json package entry must be an object")
        name = pkg.get("name")
        if not _valid_segment(name):
            raise WarmRefused("invalid package name in lake-manifest.json: %r" % (name,))
        folded_name = name.lower()
        if folded_name in seen_names:
            raise WarmRefused(
                "duplicate or case-colliding package name in lake-manifest.json: %r"
                % (name,)
            )
        seen_names.add(folded_name)
        raw_rev = pkg.get("rev")
        if raw_rev is None:
            rev = ""
        elif not isinstance(raw_rev, str):
            raise WarmRefused("invalid rev for %s in lake-manifest.json" % name)
        else:
            rev = raw_rev.strip()
        if rev and not _valid_segment(rev):
            raise WarmRefused("invalid rev for %s in lake-manifest.json: %r" % (name, raw_rev))
        out.append((name, rev))
    if not out:
        raise WarmRefused("lake-manifest.json lists no packages")
    return out


def mathlib_rev(packages):
    for name, rev in packages:
        if name.lower() == "mathlib":
            if not _valid_segment(rev):
                raise WarmRefused(
                    "the manifest mathlib entry has an empty or unsafe rev: %r" % (rev,)
                )
            return rev
    raise WarmRefused("the manifest has no mathlib entry, so there is no"
                      " generation to bind to")


def cache_roots():
    """The roots to ask, in contract order.

    An explicit `KAGAMI_LEAN_CACHE_ROOT` is asked ALONE. The contract makes that
    variable the whole repoint ("nothing needs a new contract"), so a consumer
    that quietly fell back to `~/.lean-cache` after the operator moved the cache
    would build against a generation the operator believed retired. Absent
    instead of silently redirected is the useful answer.
    """
    override = os.environ.get(ROOT_ENV)
    if override is not None:
        stripped = override.strip()
        if not stripped or "\x00" in stripped:
            raise WarmRefused(
                "%s is set to an empty, whitespace, or NUL path: %r" % (ROOT_ENV, override)
            )
        return [os.path.abspath(os.path.expanduser(stripped))]
    seen, out = set(), []
    for r in ROOT_CANDIDATES:
        if r not in seen:
            seen.add(r)
            out.append(r)
    return out


def find_generation(packages, log=None):
    """(generation_dir, root) for the manifest's mathlib revision, or raise.

    Every root is asked, in contract order. A generation directory that exists
    but has not been verified as built is still returned — the per-package check
    below is what proves it is warm, so a half-populated cache reads as the
    specific packages it lacks rather than as a missing root.
    """
    rev = mathlib_rev(packages)
    roots = cache_roots()
    for root in roots:
        gen = os.path.join(root, CACHE_SUBDIR, rev)
        if os.path.isdir(gen):
            return gen, root
    raise WarmRefused("no warm generation for mathlib %s under %s%s"
                      % (rev, ", ".join(roots),
                         " (KAGAMI_LEAN_CACHE_ROOT names only that root; it is"
                         " not consulted elsewhere on purpose)"
                         if os.environ.get(ROOT_ENV) else ""))


def match_package(gen, name):
    """The generation's own spelling of `name`, or None.

    macOS volumes are case-insensitive but lake treats module paths as case
    exact, and the estate has measured what that costs: a second spelling of a
    shared package makes lake remove what it thinks is a stale artifact, and on
    a case-folded name that removes a live olean from the shared generation
    (lane CACHE-L2SPACE-CURE-1103). So the link uses the manifest's name, which
    is what lake will look for, while the target is read back from the
    generation's own directory entry, which is what already exists.
    """
    try:
        entries = os.listdir(gen)
    except OSError:
        return None
    if name in entries:
        matches = [e for e in entries if e.lower() == name.lower()]
        if len(matches) > 1:
            raise WarmRefused(
                "case-colliding package entries in generation %s for %s: %r"
                % (gen, name, sorted(matches))
            )
        return name
    matches = [e for e in entries if e.lower() == name.lower()]
    if len(matches) > 1:
        raise WarmRefused(
            "case-colliding package entries in generation %s for %s: %r"
            % (gen, name, sorted(matches))
        )
    return matches[0] if matches else None


def package_warm(gen, spelling):
    real = os.path.join(gen, spelling)
    lean_dir = os.path.join(real, OLEAN_SUFFIX)
    if not os.path.isdir(lean_dir):
        return False, "%s has no %s" % (spelling, OLEAN_SUFFIX)
    try:
        if not os.listdir(lean_dir):
            return False, "%s is empty" % OLEAN_SUFFIX
    except OSError as exc:
        return False, "%s unreadable: %s" % (OLEAN_SUFFIX, exc)
    return True, ""


def same_dir(a, b):
    """True when two paths are the same existing directory, not just the same string.

    Needed because this estate's volumes are case-insensitive: a link written as
    `.../plausible` and a generation entry named `Plausible` are one directory,
    and comparing spellings would read that as drift. `os.path.samefile` answers
    with inodes, so the case of the spelling stops mattering; missing paths or
    regular files are never reported as the same directory.
    """
    try:
        return os.path.isdir(a) and os.path.isdir(b) and os.path.samefile(a, b)
    except OSError:
        return False


def state_of(link, gen, spelling):
    """Classify one destination path without touching it."""
    target = os.path.join(gen, spelling)
    parent = os.path.dirname(link)
    base = os.path.basename(link)
    case_collisions = []
    exact_present = False
    if os.path.isdir(parent):
        try:
            siblings = os.listdir(parent)
        except OSError:
            siblings = []
        exact_present = base in siblings
        case_collisions = [e for e in siblings if e != base and e.lower() == base.lower()]
    if not exact_present and case_collisions:
        return (
            "drift",
            "case-mismatched entry %r in .lake/packages (manifest wants %r)"
            % (case_collisions[0], base),
        )
    if os.path.islink(link):
        try:
            raw = os.readlink(link)
        except OSError:
            raw = ""
        got = ""
        if raw:
            got = raw if os.path.isabs(raw) else os.path.join(os.path.dirname(link), raw)
        if got and same_dir(got, target):
            return "linked", "already bound to the generation"
        return "drift", "symlinked to %s, manifest wants %s" % (got or "?", target)
    if os.path.isdir(link):
        try:
            empty = not os.listdir(link)
        except OSError:
            empty = False
        if empty:
            return "empty", "empty directory, a link can replace it"
        return "real", "a real directory this job does not own"
    if os.path.exists(link):
        return "file", "not a directory"
    return "missing", "absent"


def _check_packages_container(root, gen):
    """Refuse unsafe checkout container shapes before inspecting or creating links."""
    if not os.path.isdir(root):
        raise WarmRefused("checkout root is not a directory: %s" % root)
    real_root = os.path.realpath(root)
    real_gen = os.path.realpath(gen)
    if (
        same_dir(root, gen)
        or real_root == real_gen
        or real_root.startswith(real_gen + os.sep)
        or real_gen.startswith(real_root + os.sep)
    ):
        raise WarmRefused(
            "checkout root %s aliases or overlaps warm generation %s" % (root, gen)
        )
    lake_dir = os.path.join(root, ".lake")
    if os.path.islink(lake_dir):
        raise WarmRefused(
            "%s is a symlink; .lake must be a real checkout directory so builds"
            " never write through into shared state" % lake_dir
        )
    if os.path.exists(lake_dir) and not os.path.isdir(lake_dir):
        raise WarmRefused("%s exists and is not a directory" % lake_dir)
    pkgs_dir = os.path.join(lake_dir, "packages")
    if os.path.islink(pkgs_dir):
        raise WarmRefused(
            "%s is a symlink; only individual .lake/packages/<pkg> entries may be"
            " symlinks into the warm generation" % pkgs_dir
        )
    if os.path.exists(pkgs_dir) and not os.path.isdir(pkgs_dir):
        raise WarmRefused("%s exists and is not a directory" % pkgs_dir)
    return pkgs_dir


def plan(root, log=None):
    """[(name, state, note, target_or_"")] for every manifest package."""
    log = log or (lambda m: None)
    packages = manifest_packages(root)
    gen, base = find_generation(packages)
    pkgs_dir = _check_packages_container(root, gen)
    real_root = os.path.realpath(root)
    log("  warm generation %s (root %s, mathlib %s)"
        % (gen, base, mathlib_rev(packages)))
    rows = []
    for name, _rev in packages:
        spelling = match_package(gen, name)
        if spelling is None:
            rows.append((name, "absent", "the generation has no such package", ""))
            continue
        target = os.path.join(gen, spelling)
        real_target = os.path.realpath(target)
        if real_target == real_root or real_target.startswith(real_root + os.sep):
            raise WarmRefused(
                "warm generation package %s resolves inside checkout root %s"
                % (target, root)
            )
        ok, why = package_warm(gen, spelling)
        if not ok:
            rows.append((name, "cold", "%s is not built: %s" % (spelling, why), ""))
            continue
        link = os.path.join(pkgs_dir, name)
        state, note = state_of(link, gen, spelling) if os.path.isdir(pkgs_dir) \
            else ("missing", "absent")
        rows.append((name, state, note, target))
    return gen, rows


def apply_links(root, log=None):
    """Create the links this plan calls for. Returns (gen, rows_after)."""
    log = log or (lambda m: None)
    gen, rows = plan(root, log)
    pkgs_dir = os.path.join(root, ".lake", "packages")
    out = []
    for name, state, note, target in rows:
        if state in ("linked",):
            out.append((name, state, note, target))
            continue
        if not target:
            out.append((name, state, note, ""))
            continue
        if state not in ("missing", "empty"):
            out.append((name, state, "refused: %s" % note, target))
            continue
        link = os.path.join(pkgs_dir, name)
        if state == "empty":
            if os.path.islink(link):
                out.append((name, "drift", "replaced by symlink before removal", target))
                continue
            try:
                os.rmdir(link)          # only ever an EMPTY directory
            except OSError as exc:
                out.append((name, "error", "empty dir not removable: %s" % exc,
                            target))
                continue
        try:
            os.makedirs(pkgs_dir, exist_ok=True)
            _check_packages_container(root, gen)
            os.symlink(target, link)
        except OSError as exc:
            out.append((name, "error", str(exc), target))
            continue
        log("  linked .lake/packages/%s -> %s" % (name, target))
        out.append((name, "linked", "created", target))
    return gen, out


def blocking(rows, *, applied=False):
    """Packages that make a build against this generation unsound to run."""
    ready_states = APPLY_READY_STATES if applied else PLAN_READY_STATES
    bad = []
    for name, state, note, _t in rows:
        if state not in ready_states:
            bad.append("%s (%s: %s)" % (name, state, note))
    return bad


def _atomic_write_json(path, payload):
    """Write JSON atomically without following a symlink at the destination."""
    if not isinstance(path, str) or not path.strip() or "\x00" in path:
        raise ValueError("invalid --json output path: %r" % (path,))
    abs_path = os.path.abspath(path)
    if os.path.islink(abs_path):
        raise OSError("refusing to write --json through symlink: %s" % abs_path)
    if os.path.isdir(abs_path):
        raise OSError("refusing to write --json to directory: %s" % abs_path)
    parent = os.path.dirname(abs_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(
        prefix=".warm-cache-", suffix=".tmp", dir=parent or "."
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True, allow_nan=False)
            fh.write("\n")
            fh.flush()
            os.fsync(fh.fileno())
        if os.path.islink(abs_path):
            raise OSError("refusing to write --json through symlink: %s" % abs_path)
        os.replace(tmp_path, abs_path)
    except BaseException:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
        raise


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--root", default=None, help="checkout to bind (default:"
                                                " parent of scripts/)")
    mode = ap.add_mutually_exclusive_group()
    mode.add_argument("--plan", action="store_true", help="read-only report"
                                                          " (default)")
    mode.add_argument("--apply", action="store_true", help="create the links")
    ap.add_argument("--json", dest="json_out", help="write the report here")
    ap.add_argument("--quiet", action="store_true")
    args = ap.parse_args(argv)

    log = (lambda m: None) if args.quiet else print
    try:
        root = repo_root(args.root)
        gen, rows = (apply_links(root, log) if args.apply else plan(root, log))
    except WarmRefused as exc:
        print("WARM-CACHE REFUSED: %s" % exc)
        print("  This host has no usable warm generation, so the corpus must not"
              " be built from source here either. A bounded `lake exe cache get`"
              " is the fallback for a runner with no estate cache; on the estate"
              " the answer is to warm the generation, not to download a second"
              " copy of it.")
        return 1

    bad = blocking(rows, applied=bool(args.apply))
    if args.json_out is not None:
        payload = {
            "root": root,
            "generation": gen,
            "applied": bool(args.apply),
            "packages": [{"name": n, "state": s, "note": d, "target": t}
                         for n, s, d, t in rows],
            "blocking": bad,
            "ready": not bad,
        }
        try:
            _atomic_write_json(args.json_out, payload)
        except (OSError, ValueError) as exc:
            print("WARM-CACHE ERROR: cannot write --json %s: %s"
                  % (args.json_out, exc), file=sys.stderr)
            return 2

    counts = {}
    for _n, s, _d, _t in rows:
        counts[s] = counts.get(s, 0) + 1
    print("warm cache bind — %s" % root)
    print("  generation: %s" % gen)
    print("  packages: %s" % ", ".join("%s=%d" % kv for kv in sorted(counts.items())))
    for n, s, d, _t in rows:
        if s in ("linked",):
            continue
        print("  %s: %s — %s" % (n, s, d))
    if bad:
        print("NOT READY (%d package(s)) — refusing to build against this"
              " generation: %s" % (len(bad), "; ".join(bad[:3])))
        return 1
    print("READY: %d package(s) resolve to the warm generation%s"
          % (len(rows), "" if args.apply else " (plan only, nothing written)"))
    return 0


if __name__ == "__main__":
    sys.exit(main())
