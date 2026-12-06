#!/usr/bin/env python3
"""Tests for scripts/warm_cache.py — the CI cache-bind instrument.

Hermetic: every case builds a temporary fake generation and points
KAGAMI_LEAN_CACHE_ROOT at it, so nothing reads or writes the machine-wide cache
and nothing needs a Lean toolchain. What is under test is the safety of the
bind, not lake's behaviour: the instrument must only ever CREATE a link where
nothing real stands, must refuse to touch a package bound elsewhere, and must
report a cold or absent generation instead of letting a from-source build start.
"""

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)

import warm_cache as W  # noqa: E402

REV = "0123456789abcdef0123456789abcdef0123456789"
PACKAGES = ["mathlib", "batteries", "Cli"]


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
    return path


class Fixture(unittest.TestCase):
    """A checkout plus a fake warm generation, with the root forced by env."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="warmcache-")
        self.addCleanup(shutil.rmtree, self.tmp, True)
        self.root = os.path.join(self.tmp, "checkout")
        self.cache = os.path.join(self.tmp, "cache")
        self.gen = os.path.join(self.cache, "mathlib", REV)
        os.makedirs(self.root)
        os.makedirs(self.gen)
        manifest = {"version": "1.2.0",
                    "packages": [{"name": n, "rev": REV,
                                  "url": "https://example.invalid/%s" % n}
                                 for n in PACKAGES]}
        write(os.path.join(self.root, "lake-manifest.json"),
              json.dumps(manifest) + "\n")
        # the cache layout the contract names: <gen>/<pkg>/.lake/build/lib/lean
        for n in PACKAGES:
            write(os.path.join(self.gen, n, ".lake", "build", "lib", "lean",
                               "%s.olean" % n), "olean")
        self._env = os.environ.get(W.ROOT_ENV)
        os.environ[W.ROOT_ENV] = self.cache
        self.addCleanup(self._restore_env)

    def _restore_env(self):
        if self._env is None:
            os.environ.pop(W.ROOT_ENV, None)
        else:
            os.environ[W.ROOT_ENV] = self._env

    def link(self, name):
        return os.path.join(self.root, ".lake", "packages", name)

    def states(self, rows=None):
        rows = rows if rows is not None else W.plan(self.root)[1]
        return {n: s for n, s, _d, _t in rows}

    def tree(self, path):
        """(relpath, islink_target_or_"") for everything under path."""
        out = []
        for dirpath, dirnames, filenames in os.walk(path):
            dirnames.sort()
            for f in sorted(filenames):
                full = os.path.join(dirpath, f)
                out.append((os.path.relpath(full, path),
                            os.readlink(full) if os.path.islink(full) else ""))
        return sorted(out)


class Plan(Fixture):

    def test_a_fresh_checkout_is_all_missing(self):
        self.assertEqual(self.states(), {n: "missing" for n in PACKAGES})

    def test_apply_links_every_package_and_reports_ready(self):
        _gen, rows = W.apply_links(self.root)
        self.assertEqual(self.states(rows), {n: "linked" for n in PACKAGES})
        for n in PACKAGES:
            self.assertTrue(os.path.islink(self.link(n)), n)
            self.assertTrue(W.same_dir(self.link(n), os.path.join(self.gen, n)))

    def test_apply_is_idempotent(self):
        before = self.tree(self.gen)
        W.apply_links(self.root)
        _gen, rows = W.apply_links(self.root)
        self.assertEqual(self.states(rows), {n: "linked" for n in PACKAGES})
        self.assertEqual(self.tree(self.gen), before)

    def test_the_generation_is_never_written_to(self):
        """The whole point of a bind: read the cache, write nothing into it."""
        before = self.tree(self.gen)
        W.apply_links(self.root)
        self.assertEqual(self.tree(self.gen), before)
        # and the checkout's own build dir is NOT pre-created by the instrument
        self.assertFalse(os.path.exists(os.path.join(self.root, ".lake",
                                                     "build")))

    def test_a_package_the_generation_lacks_blocks_the_build(self):
        shutil.rmtree(os.path.join(self.gen, "Cli"))
        rows = W.plan(self.root)[1]
        self.assertEqual(self.states(rows)["Cli"], "absent")
        self.assertTrue(any(e.startswith("Cli ") for e in W.blocking(rows)))
        _gen, after = W.apply_links(self.root)
        self.assertFalse(os.path.exists(self.link("Cli")),
                         "a missing package must not get a dangling link")

    def test_an_unbuilt_package_is_cold_not_warm(self):
        shutil.rmtree(os.path.join(self.gen, "batteries", ".lake"))
        rows = W.plan(self.root)[1]
        self.assertEqual(self.states(rows)["batteries"], "cold")
        self.assertTrue(W.blocking(rows))
        W.apply_links(self.root)
        self.assertFalse(os.path.islink(self.link("batteries")),
                         "a cold package must not be bound — lake would then"
                         " build Mathlib from source inside the shared tree")

    def test_an_empty_directory_is_replaced_by_a_link(self):
        os.makedirs(self.link("Cli"))
        self.assertEqual(self.states()["Cli"], "empty")
        W.apply_links(self.root)
        self.assertTrue(os.path.islink(self.link("Cli")))

    def test_a_populated_real_directory_is_never_removed(self):
        """The destructive case. A real dir means something else owns it."""
        planted = write(os.path.join(self.link("Cli"), "someone-elses.olean"),
                        "payload")
        self.assertEqual(self.states()["Cli"], "real")
        _gen, rows = W.apply_links(self.root)
        self.assertTrue(os.path.isfile(planted), "the instrument deleted work")
        self.assertFalse(os.path.islink(self.link("Cli")))
        self.assertTrue(any(e.startswith("Cli (real") for e in W.blocking(rows)),
                        "a real dir must read as blocking, so CI refuses to"
                        " build against a tree it does not own")

    def test_a_regular_file_in_place_of_a_package_is_reported(self):
        write(self.link("Cli"), "not a directory")
        self.assertEqual(self.states()["Cli"], "file")
        W.apply_links(self.root)
        self.assertFalse(os.path.islink(self.link("Cli")))

    def test_a_link_elsewhere_is_drift_and_is_left_alone(self):
        other = os.path.join(self.tmp, "other-gen")
        os.makedirs(os.path.join(other, "Cli", ".lake", "build", "lib", "lean"))
        os.makedirs(os.path.dirname(self.link("Cli")), exist_ok=True)
        os.symlink(other, self.link("Cli"))
        rows = W.plan(self.root)[1]
        self.assertEqual(self.states(rows)["Cli"], "drift")
        W.apply_links(self.root)
        self.assertEqual(os.readlink(self.link("Cli")), other,
                         "drift must be reported, not silently repointed")

    def test_an_unreadable_symlink_reports_question_mark_not_parent_dir(self):
        os.makedirs(os.path.dirname(self.link("Cli")), exist_ok=True)
        os.symlink(os.path.join(self.tmp, "target"), self.link("Cli"))
        real_readlink = os.readlink

        def boom(_path):
            raise OSError("unreadable")

        os.readlink = boom
        try:
            state, note = W.state_of(self.link("Cli"), self.gen, "Cli")
        finally:
            os.readlink = real_readlink
        self.assertEqual(state, "drift")
        self.assertIn("symlinked to ?,", note)

    def test_a_link_to_the_same_generation_by_another_spelling_is_linked(self):
        """Case-insensitive volumes: `.../plausible` and `Plausible` are one dir.

        Comparing spellings instead of inodes would call this drift and refuse a
        perfectly good bind; comparing inodes is what makes the check true on
        both this host and a case-sensitive CI runner.
        """
        probe = os.path.join(self.tmp, "case-probe")
        os.makedirs(os.path.join(probe, "Mixed"))
        case_insensitive = os.path.isdir(os.path.join(self.tmp,
                                                      "case-probe", "mixed"))
        if not case_insensitive:
            self.skipTest("volume is case-sensitive; nothing to fold")
        os.makedirs(os.path.dirname(self.link("Cli")), exist_ok=True)
        os.symlink(os.path.join(self.gen, "cli"), self.link("Cli"))
        self.assertEqual(self.states()["Cli"], "linked")


class Roots(Fixture):

    def test_an_explicit_root_is_asked_alone(self):
        """KAGAMI_LEAN_CACHE_ROOT is the whole repoint; falling back would
        build against a generation the operator moved away from."""
        os.environ[W.ROOT_ENV] = os.path.join(self.tmp, "moved-away")
        with self.assertRaises(W.WarmRefused) as cm:
            W.find_generation(W.manifest_packages(self.root))
        self.assertIn("moved-away", str(cm.exception))
        self.assertNotIn(self.cache, str(cm.exception))

    def test_the_contract_roots_are_tried_in_order(self):
        self.assertEqual(W.cache_roots(), [self.cache])
        del os.environ[W.ROOT_ENV]
        roots = W.cache_roots()
        self.assertEqual(roots[0], os.path.expanduser("~/.lean-cache-ci"))
        self.assertIn(os.path.expanduser("~/.lean-cache"), roots)

    def test_no_manifest_is_a_refusal(self):
        empty = os.path.join(self.tmp, "empty")
        os.makedirs(empty)
        with self.assertRaises(W.WarmRefused):
            W.manifest_packages(empty)

    def test_a_manifest_without_mathlib_is_a_refusal(self):
        write(os.path.join(self.root, "lake-manifest.json"),
              json.dumps({"packages": [{"name": "batteries", "rev": REV}]}))
        with self.assertRaises(W.WarmRefused):
            W.mathlib_rev(W.manifest_packages(self.root))

    def test_an_absent_generation_is_reported_not_built(self):
        shutil.rmtree(self.gen)
        with self.assertRaises(W.WarmRefused):
            W.find_generation(W.manifest_packages(self.root))

    def test_empty_or_unsafe_mathlib_rev_is_refused(self):
        # Empty rev used to resolve os.path.join(cache, "mathlib", "") to the
        # existing <cache>/mathlib parent directory instead of refusing.
        for bad_rev in ("", "   ", "../escape", "a/b"):
            write(
                os.path.join(self.root, "lake-manifest.json"),
                json.dumps({"packages": [{"name": "mathlib", "rev": bad_rev}]}),
            )
            with self.assertRaises(W.WarmRefused):
                W.find_generation(W.manifest_packages(self.root))

    def test_unsafe_package_name_or_malformed_manifest_shape_is_refused(self):
        for bad_manifest in (
            json.dumps(["not", "an", "object"]),
            json.dumps({"packages": "not-a-list"}),
            json.dumps({"packages": ["not-a-dict"]}),
            json.dumps({"packages": [{"name": "../escape", "rev": REV}]}),
            json.dumps({"packages": [{"name": "a/b", "rev": REV}]}),
            json.dumps({"packages": [{"rev": REV}, {"name": "mathlib", "rev": REV}]}),
            json.dumps({"packages": [{"name": "", "rev": REV}, {"name": "mathlib", "rev": REV}]}),
            json.dumps({
                "packages": [
                    {"name": "mathlib", "rev": REV},
                    {"name": "Cli", "rev": REV},
                    {"name": "cli", "rev": REV},
                ]
            }),
        ):
            write(os.path.join(self.root, "lake-manifest.json"), bad_manifest)
            with self.assertRaises(W.WarmRefused):
                W.manifest_packages(self.root)

    def test_empty_or_whitespace_cache_root_env_is_refused(self):
        for bad_env in ("", "   ", "\t"):
            os.environ[W.ROOT_ENV] = bad_env
            with self.assertRaises(W.WarmRefused):
                W.cache_roots()

    def test_same_dir_rejects_missing_paths_and_regular_files(self):
        missing = os.path.join(self.tmp, "does-not-exist")
        self.assertFalse(W.same_dir(missing, missing))
        f_path = write(os.path.join(self.tmp, "regular-file"), "content")
        self.assertFalse(W.same_dir(f_path, f_path))

    def test_symlinked_or_file_lake_containers_and_generation_aliasing_refused(self):
        # 1. .lake/packages as a symlink into the shared generation (PACKAGES-IN-CACHE)
        lake_dir = os.path.join(self.root, ".lake")
        pkgs_dir = os.path.join(lake_dir, "packages")
        os.makedirs(lake_dir, exist_ok=True)
        os.symlink(self.gen, pkgs_dir)
        with self.assertRaises(W.WarmRefused):
            W.plan(self.root)
        with self.assertRaises(W.WarmRefused):
            W.apply_links(self.root)
        os.unlink(pkgs_dir)

        # 2. .lake/packages as a regular file or dangling symlink
        write(pkgs_dir, "not a directory")
        with self.assertRaises(W.WarmRefused):
            W.plan(self.root)
        os.unlink(pkgs_dir)
        os.symlink(os.path.join(self.tmp, "dangling"), pkgs_dir)
        with self.assertRaises(W.WarmRefused):
            W.plan(self.root)
        os.unlink(pkgs_dir)
        os.rmdir(lake_dir)

        # 3. .lake itself as a symlink or regular file
        other_lake = os.path.join(self.tmp, "other-lake")
        os.makedirs(other_lake)
        os.symlink(other_lake, lake_dir)
        with self.assertRaises(W.WarmRefused):
            W.plan(self.root)
        os.unlink(lake_dir)
        write(lake_dir, "not a directory")
        with self.assertRaises(W.WarmRefused):
            W.plan(self.root)
        os.unlink(lake_dir)

        # 4. checkout root aliasing the warm generation itself
        write(
            os.path.join(self.gen, "lake-manifest.json"),
            json.dumps({"packages": [{"name": "mathlib", "rev": REV}]}),
        )
        with self.assertRaises(W.WarmRefused):
            W.plan(self.gen)


class Cli(Fixture):

    def run_cli(self, *args):
        argv = [sys.executable, os.path.join(SCRIPT_DIR, "warm_cache.py")] + \
            list(args)
        return subprocess.run(argv, capture_output=True, text=True, cwd=SCRIPT_DIR)

    def test_plan_exits_ready_and_writes_nothing(self):
        proc = self.run_cli("--root", self.root, "--plan")
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertIn("READY", proc.stdout)
        self.assertIn("plan only", proc.stdout)
        self.assertFalse(os.path.exists(os.path.join(self.root, ".lake")))

    def test_apply_then_plan_is_linked(self):
        self.assertEqual(self.run_cli("--root", self.root, "--apply")
                         .returncode, 0)
        self.assertEqual(self.states(), {n: "linked" for n in PACKAGES})

    def test_a_blocking_package_exits_one(self):
        shutil.rmtree(os.path.join(self.gen, "batteries", ".lake"))
        proc = self.run_cli("--root", self.root, "--apply")
        self.assertEqual(proc.returncode, 1, proc.stdout)
        self.assertIn("NOT READY", proc.stdout)
        self.assertIn("batteries", proc.stdout)

    def test_a_missing_generation_exits_one_with_the_reason(self):
        shutil.rmtree(self.gen)
        proc = self.run_cli("--root", self.root, "--apply")
        self.assertEqual(proc.returncode, 1, proc.stdout)
        self.assertIn("WARM-CACHE REFUSED", proc.stdout)
        self.assertIn("bounded", proc.stdout,
                      "the message must name the fallback for a non-estate runner")

    def test_json_records_states_and_readiness(self):
        out = os.path.join(self.tmp, "warm.json")
        proc = self.run_cli("--root", self.root, "--apply", "--json", out)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        with open(out, encoding="utf-8") as fh:
            d = json.load(fh)
        self.assertTrue(d["ready"])
        self.assertTrue(d["applied"])
        self.assertEqual(d["generation"], self.gen)
        self.assertEqual(sorted(p["name"] for p in d["packages"]),
                         sorted(PACKAGES))
        self.assertEqual({p["state"] for p in d["packages"]}, {"linked"})
        self.assertEqual(d["blocking"], [])

    def test_json_creates_missing_parent_directory(self):
        out = os.path.join(self.tmp, "nested", "dir", "warm.json")
        proc = self.run_cli("--root", self.root, "--plan", "--json", out)
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertTrue(os.path.isfile(out))

    def test_json_refuses_symlink_directory_and_empty_path(self):
        victim = write(os.path.join(self.tmp, "victim.txt"), "keep-me\n")
        sym_out = os.path.join(self.tmp, "link.json")
        os.symlink(victim, sym_out)
        for bad_out in (sym_out, self.tmp, ""):
            proc = self.run_cli("--root", self.root, "--plan", "--json", bad_out)
            self.assertEqual(proc.returncode, 2, proc.stdout + proc.stderr)
        with open(victim, encoding="utf-8") as fh:
            self.assertEqual(fh.read(), "keep-me\n")

    def test_empty_root_exits_refused(self):
        proc = self.run_cli("--root", "", "--plan")
        self.assertEqual(proc.returncode, 1, proc.stdout + proc.stderr)
        self.assertIn("WARM-CACHE REFUSED", proc.stdout)


class HardeningSafety(Fixture):
    """Pin APFS casing, bidirectional aliasing, NUL paths, and fail-closed states."""

    def test_case_colliding_link_name_is_drift_on_case_insensitive_volume(self):
        probe = os.path.join(self.tmp, "case-probe2")
        os.makedirs(os.path.join(probe, "Mixed"))
        if not os.path.isdir(os.path.join(probe, "mixed")):
            self.skipTest("volume is case-sensitive; nothing to collide")
        pkgs_dir = os.path.join(self.root, ".lake", "packages")
        os.makedirs(pkgs_dir, exist_ok=True)
        # Wrong casing for the link entry itself (`cli` instead of manifest `Cli`).
        os.symlink(os.path.join(self.gen, "Cli"), os.path.join(pkgs_dir, "cli"))
        self.assertEqual(self.states()["Cli"], "drift")

    def test_bidirectional_aliasing_generation_or_pkg_inside_repo_refused(self):
        # 1. Warm generation nested inside the checkout root
        nested_cache = os.path.join(self.root, "inner-cache")
        nested_gen = os.path.join(nested_cache, "mathlib", REV)
        for n in PACKAGES:
            write(
                os.path.join(nested_gen, n, ".lake", "build", "lib", "lean", "%s.olean" % n),
                "olean",
            )
        os.environ[W.ROOT_ENV] = nested_cache
        with self.assertRaises(W.WarmRefused):
            W.plan(self.root)

        # 2. Generation package target symlinked back inside the checkout root
        os.environ[W.ROOT_ENV] = self.cache
        inside = os.path.join(self.root, "loopback-pkg")
        write(os.path.join(inside, ".lake", "build", "lib", "lean", "Cli.olean"), "olean")
        cli_gen = os.path.join(self.gen, "Cli")
        shutil.rmtree(cli_gen)
        os.symlink(inside, cli_gen)
        with self.assertRaises(W.WarmRefused):
            W.plan(self.root)

    def test_nul_and_empty_paths_refused(self):
        for bad in ("", "   ", "bad\x00root"):
            with self.assertRaises(W.WarmRefused):
                W.repo_root(bad)
        with self.assertRaises(ValueError):
            W._atomic_write_json("bad\x00out.json", {"ok": True})

    def test_repo_root_expands_a_leading_tilde(self):
        # A quoted `--root "~/checkout"` reaches the instrument unexpanded;
        # it must name the same directory as the shell would.
        old_home = os.environ.get("HOME")
        os.environ["HOME"] = self.tmp
        try:
            self.assertEqual(W.repo_root("~/checkout"),
                             os.path.abspath(self.root))
        finally:
            if old_home is None:
                os.environ.pop("HOME", None)
            else:
                os.environ["HOME"] = old_home

    def test_blocking_uses_fail_closed_allowlist(self):
        # Unknown state must always block (fail-closed)
        unknown_rows = [("mathlib", "mystery_state", "unexpected", None)]
        self.assertEqual(len(W.blocking(unknown_rows, applied=False)), 1)
        self.assertEqual(len(W.blocking(unknown_rows, applied=True)), 1)
        # Missing/empty are non-blocking in plan mode, blocking in applied mode
        plan_rows = [
            ("mathlib", "linked", "ok", "/gen/mathlib"),
            ("batteries", "missing", "will link", "/gen/batteries"),
            ("Cli", "empty", "empty dir", "/gen/Cli"),
        ]
        self.assertEqual(W.blocking(plan_rows, applied=False), [])
        applied_blockers = W.blocking(plan_rows, applied=True)
        self.assertEqual(len(applied_blockers), 2)
        self.assertTrue(any(b.startswith("batteries ") for b in applied_blockers))
        self.assertTrue(any(b.startswith("Cli ") for b in applied_blockers))


if __name__ == "__main__":
    unittest.main(verbosity=2)
