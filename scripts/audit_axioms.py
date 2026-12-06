#!/usr/bin/env python3
"""Executable axiom / sorry gate for the `economy` Lean 4 corpus.

The repository claims one thing above everything else (CLAUDE.md "The
invariant"): zero `sorry`, zero user-defined axioms, and every exported
theorem kernel-clean under `[propext, Classical.choice, Quot.sound]`.  Until
now that claim was only prose in README.md, so nothing stopped it from going
stale.  This script turns the prose into a gate.

Modes
-----
default / ``--check``
    Static gate, no compiler needed:

    * comment- and string-stripped scans, so the word "sorry" inside a
      docstring cannot be counted as code and a real one cannot hide in prose;
    * a declaration census with full Lean names resolved through the
      ``namespace`` stack;
    * hard bans: ``sorry``, ``native_decide``, ``sorryAx``, user ``axiom``
      declarations, and the TN placeholders CLAUDE.md hard rule 2 forbids
      (``:= True``, ``:= PUnit``, ``:= trivial``, ``:= ⊥``);
    * README parity: the machine census block must equal what the corpus
      actually contains, and every theorem cited in the Receipts table must
      still resolve to a live declaration;
    * forecast-table parity: every ``Economy/<File>.lean:<N>`` citation in
      ``forecasts/forecast_table.md`` must name, in its own context, a
      declaration the census measures at exactly that line — the one
      citation form that moves with every edit above the cited
      declaration, and nothing was watching it (see
      ``forecast_violations``);
    * ``.github/workflows/ci.yml`` invariants, including symlink-safe cache
      seeding (a symlinked ``.lake/packages/<pkg>`` prefix lets an unguarded
      ``lake exe cache get`` write through into the machine-wide cache);
    * the prose-doc contract: every ``make``/``lake build`` command the guide
      or the README authorises must name a rule the Makefile defines or a
      target ``lakefile.toml`` declares, every module the guide's spine
      inventories must exist, every ``hard rule <n>`` this script cites must
      still be a numbered rule in ``CLAUDE.md``, and no prose may carry
      ``\\'``-style quoting residue or a hand-typed count (``CLAUDE.md``
      forbids copying counts in; the generated census block is the one
      sanctioned copy). See ``guide_violations``.

``--verify-kernel``
    Everything above, plus the compiler: generate ``#print axioms`` probe
    harnesses (batched, because a single Lean parse error stops the compiler
    reporting anything after it), run them with ``lake -d <root> env lean``,
    and require that every public theorem/lemma in the census is reported by
    the kernel and that each reported axiom set is a subset of the allowed
    foundational axioms.

Exit status: ``0`` clean, ``1`` violations found, ``2`` the gate could not run
(missing toolchain).  A gate that cannot run never reports success.

Usage
-----
    python3 scripts/audit_axioms.py --check
    python3 scripts/audit_axioms.py --check --verify-kernel
    python3 scripts/audit_axioms.py --check --json /tmp/axiom-audit.json
    python3 scripts/audit_axioms.py --print-census
    python3 scripts/audit_axioms.py --write-census
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

try:
    import tomllib
except ImportError:  # pragma: no cover - Python < 3.11 fallback
    tomllib = None

# --------------------------------------------------------------------------
# Contract constants
# --------------------------------------------------------------------------

#: The only axioms a kernel-clean Lean 4 proof may rest on.
ALLOWED_AXIOMS = ("propext", "Classical.choice", "Quot.sound")

#: Markers of the machine-readable census block in README.md.
CENSUS_BEGIN = "audit-census:begin"
CENSUS_END = "audit-census:end"

#: Census keys README.md must carry, in the order --print-census emits them.
#:   lean_files            how many .lean files the gate scanned
#:   theorem_count         `theorem` declarations (any visibility)
#:   lemma_count           `lemma` declarations
#:   other_decl_count      def/abbrev/structure/class/instance/opaque/axiom
#:   private_decls         declarations `private` (the kernel cannot see them
#:                         from an importing file, so they are not kernel-checked)
#:   public_kernel_decls   theorem+lemma declarations the kernel gate must answer for
#:   sorry_in_code         `sorry` tokens outside comments and strings
#:   native_decide_in_code `native_decide` tokens outside comments
#:   user_axioms           `axiom` declarations in this corpus
#:   placeholders          theorem/lemma bodies of `:= True|PUnit|trivial|⊥`
#:   theorem_citations     corpus names README.md cites and must keep resolving
#:   allowed_axioms        the kernel-clean axiom profile
CENSUS_KEYS = (
    "lean_files",
    "theorem_count",
    "lemma_count",
    "other_decl_count",
    "private_decls",
    "public_kernel_decls",
    "sorry_in_code",
    "native_decide_in_code",
    "user_axioms",
    "placeholders",
    "theorem_citations",
    "allowed_axioms",
)

#: ---------------------------------------------------------------------
#: Host fairness for the kernel pass.
#:
#: `lake env lean` is invisible to `lean-build-slot.py`: it fans out per-core
#: `lean` children that compete with every admitted `lake build` on the host.
#: So the kernel pass takes a slot before each probe batch and releases it on
#: the way out. If no lease is held (clean checkout, --no-slot, an adapter the
#: estate does not run), the batch is bounded by PROBE_UNLEASED_S instead, and
#: a lease failure is reported rather than run around.
#: ---------------------------------------------------------------------
SLOT_SCRIPT = os.path.expanduser("~/.claude/scripts/lean-build-slot.py")
SLOT_HELD_ENV = "KAGAMI_LEAN_BUILD_SLOT_HELD"
LOCKS_DIR_ENV = "KAGAMI_LOCKS_DIR"
DEFAULT_LOCKS_DIR = "/tmp/kagami-locks"
SLOT_WAIT = 180  # seconds to wait for a free build slot
PROBE_UNLEASED_S = 120  # estate bound on an unleased `lake env lean`
# Measured twice on the same 18-core estate host with warm caches. Idle, the
# whole `--verify-kernel` pass is 4 batches over the public declarations in
# 109.44s at head bac6a9e3, and 273.48s under contention, where one batch spent
# 171.5s waiting for a slot and still finished inside its bound. The bound was
# then broken, by this repository's own CI: on 2026-11-14, with the CI kernel
# leg running the same pass on the same host, batch 3 (80 declarations) passed
# 300s without answering -- rc=124, whole pass 842.20s, and lake reported
# `batteries: repository has local changes` on `.lake/packages/batteries`, which
# is a symlink into the machine-wide cache. That gate then printed 81 violations
# reading like an unsound corpus, when the kernel had simply never been asked.
#
# So 300s is a bound a busy host CAN exceed while nothing is wrong with the
# corpus. It stays small because `batches x bound` must fit the CI job's
# 45-minute ceiling, and what changed is what a wall means: a walled batch is
# split and retried, and a wall that survives splitting down to one declaration
# exits EX_TEMPFAIL as unverified, never as a soundness verdict.
PROBE_LEASED_S = 300  # backstop while a slot is held
#: A walled batch is halved and retried until the chunk is this small; at one
#: declaration there is nothing left to split, so it is reported unverified.
WALL_SPLIT_FLOOR = 1
#: Cap on the split depth of one lineage (80 -> 40 -> 20 -> 10 -> 5 -> 2 -> 1),
#: so a wedged compiler cannot make the pass grow without bound.
WALL_SPLIT_DEPTH = 7
#: Prefix on an error that means "the compiler did not answer", as opposed to
#: "the kernel answered and the answer is bad". Readers route on this: the first
#: is a host condition worth retrying, the second is a soundness red.
WALL_TAG = "kernel-incomplete: "
#: EX_TEMPFAIL. The gate exits this when the kernel pass could not be completed:
#: no soundness verdict was produced, and CI must not be read as either green or
#: red on the corpus. The estate already uses 75 for "queue and retry".
EX_TEMPFAIL = 75

#: Kinds the kernel can be asked about with `#print axioms`.
KERNEL_KINDS = ("theorem", "lemma")

#: All declaration kinds the census counts.
DECL_KINDS = KERNEL_KINDS + (
    "def",
    "abbrev",
    "structure",
    "class",
    "instance",
    "axiom",
    "opaque",
)

MODIFIERS = (
    "private",
    "protected",
    "public",
    "noncomputable",
    "partial",
    "unsafe",
    "meta",
    "local",
    "scoped",
)

#: Bodies that compile but prove nothing (CLAUDE.md hard rule 2). Detection is
#: signature-aware: `:= True` on a theorem line, after a multi-line signature,
#: or on the next line when the signature ends in `:=`.
PLACEHOLDER_BODIES = ("True", "PUnit", "trivial", "⊥")

# --------------------------------------------------------------------------
# Comment / string stripping
# --------------------------------------------------------------------------

_HEX_DIGITS = frozenset("0123456789abcdefABCDEF")
_INTERP_SPACE_PREFIXES = frozenset(("s", "m", "f"))


def _is_ident_char(ch):
    """True when `ch` can belong to a Lean identifier (and thus precede a prime)."""
    return ch.isalnum() or ch in "_'»"


def _is_interpolated_string_start(text, quote_idx):
    """True when `text[quote_idx] == '"'` opens a Lean interpolated string.

    Supports `<prefix>!"..."` (for `s!`, `m!`, `f!` and custom interpolators)
    and `(s|m|f)! "..."` with horizontal whitespace between `!` and `"`. Plain
    macro calls such as `panic! "msg {not_code}"` remain plain strings.
    """
    if quote_idx <= 0:
        return False
    if text[quote_idx - 1] == "!":
        return quote_idx >= 2 and _is_ident_char(text[quote_idx - 2])
    j = quote_idx - 1
    while j >= 0 and text[j] in " \t":
        j -= 1
    if j <= 0 or text[j] != "!":
        return False
    k = j - 1
    while k >= 0 and _is_ident_char(text[k]):
        k -= 1
    return text[k + 1:j] in _INTERP_SPACE_PREFIXES


def _scan_interpolated_string(text, quote_idx):
    r"""Return `(end_idx, blank_spans)` for an interpolated string, or `(-1, [])`.

    Literal chunks are masked (honoring backslash escapes like `\\`, `\"`, and
    `\{`), while `{...}` holes are lexed recursively so live code inside holes
    remains visible to token scans and comments/strings inside holes are masked.
    """
    i, n = quote_idx + 1, len(text)
    lit_start = quote_idx
    spans = []
    while i < n:
        ch = text[i]
        if ch == "\\":
            i += 2
            continue
        if ch == '"':
            spans.append((lit_start, i + 1))
            return i + 1, spans
        if ch == "{":
            spans.append((lit_start, i))
            end_hole, hole_spans = _strip_segment(text, i + 1, stop_at_rbrace=True)
            if end_hole == -1:
                return -1, []
            spans.extend(hole_spans)
            lit_start = end_hole + 1
            i = end_hole + 1
            continue
        i += 1
    return -1, []


def _strip_segment(text, start, stop_at_rbrace=False):
    """Scan Lean source from `start`, collecting `(lo, hi)` spans to blank."""
    spans = []
    i, n = start, len(text)
    block_depth = 0
    block_start = -1
    brace_depth = 1 if stop_at_rbrace else 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if block_depth:
            if ch == "/" and nxt == "-":
                block_depth += 1
                i += 2
                continue
            if ch == "-" and nxt == "/":
                block_depth -= 1
                i += 2
                if block_depth == 0:
                    spans.append((block_start, i))
                    block_start = -1
                continue
            i += 1
            continue
        if stop_at_rbrace:
            if ch == "{":
                brace_depth += 1
                i += 1
                continue
            if ch == "}":
                brace_depth -= 1
                if brace_depth == 0:
                    return i, spans
                i += 1
                continue
        if ch == "/" and nxt == "-":
            block_depth = 1
            block_start = i
            # Lean 4 doc-comment openers `/--` and `/-!` consume 3 characters
            # before nested comment scanning, so `/--/` is an open doc comment
            # whose body begins with `/`, not a self-closing comment.
            third = text[i + 2] if i + 2 < n else ""
            i += 3 if third in ("-", "!") else 2
            continue
        if ch == "-" and nxt == "-":
            end = text.find("\n", i + 2)
            end = n if end == -1 else end
            spans.append((i, end))
            i = end
            continue
        if ch == "«":
            close = text.find("»", i + 1)
            if close != -1 and "\n" not in text[i + 1:close]:
                i = close + 1
                continue
            i += 1
            continue
        if ch == "r" and (i == 0 or not _is_ident_char(text[i - 1])):
            j = i + 1
            while j < n and text[j] == "#":
                j += 1
            hashes = j - (i + 1)
            if j < n and text[j] == '"':
                close = _find_raw_string_end(text, j + 1, "#" * hashes)
                if close != -1:
                    end = close + 1 + hashes
                    spans.append((i, end))
                    i = end
                    continue
                i = j + 1
                continue
        if ch == "#":
            j = i
            while j < n and text[j] == "#":
                j += 1
            hashes = j - i
            if hashes and text[j:j + 2] == "[[":
                close = text.find("]]" + "#" * hashes, j + 2)
                if close != -1:
                    end = close + 2 + hashes
                    spans.append((i, end))
                    i = end
                    continue
                i = j + 2
                continue
            if hashes and j < n and text[j] == '"':
                close = _find_raw_string_end(text, j + 1, "#" * hashes)
                if close != -1:
                    end = close + 1 + hashes
                    spans.append((i, end))
                    i = end
                    continue
                i = j + 1
                continue
            i += 1
            continue
        if ch == '"':
            if _is_interpolated_string_start(text, i):
                end, interp_spans = _scan_interpolated_string(text, i)
                if end != -1:
                    spans.extend(interp_spans)
                    i = end
                else:
                    i += 1
                continue
            close = _find_string_end(text, i + 1)
            if close == -1:
                i += 1
                continue
            spans.append((i, close + 1))
            i = close + 1
            continue
        if ch == "'":
            if i == 0 or not _is_ident_char(text[i - 1]):
                close = _find_char_end(text, i + 1)
                if close != -1:
                    spans.append((i, close + 1))
                    i = close + 1
                    continue
            i += 1
            continue
        i += 1
    if block_depth:
        if stop_at_rbrace:
            return -1, []
        spans.append((block_start, n))
    if stop_at_rbrace:
        return -1, []
    return n, spans


def strip_comments(text):
    """Blank out Lean comments and string literals, keeping offsets intact.

    Lean block comments ``/- ... -/`` nest and doc comments ``/-- ... -/`` and
    ``/-! ... -/`` consume a 3-character opener before nested scanning. ``--``
    runs to end of line. Plain strings, raw strings (``r#"..."#``, ``r"..."``,
    legacy ``#"..."#``, and ``#[[...]]#``), literal segments of interpolated
    strings (keeping ``{...}`` expression holes live), and character literals
    (never identifier primes like ``h1'``) are blanked while preserving length
    and newline positions.
    """
    out = list(text)
    _, spans = _strip_segment(text, 0, stop_at_rbrace=False)
    for lo, hi in spans:
        _blank(out, lo, hi)
    return "".join(out)


def _blank(out, start, stop):
    for k in range(start, min(stop, len(out))):
        if out[k] != "\n":
            out[k] = " "


def _find_string_end(text, start):
    i, n = start, len(text)
    while i < n:
        if text[i] == "\\":
            i += 2
            continue
        if text[i] == '"':
            return i
        i += 1
    return -1


def _find_raw_string_end(text, start, term):
    """Index of the closing quote of a raw string terminated by `"` + `term`, or -1."""
    return text.find('"' + term, start)


def _find_char_end(text, start):
    """Index of the closing `'` for a Lean 4 character literal, or -1."""
    n = len(text)
    if start >= n or text[start] in ("\n", "'"):
        return -1
    if text[start] == "\\":
        if start + 1 >= n or text[start + 1] == "\n":
            return -1
        esc = text[start + 1]
        if esc == "x":
            if (start + 4 < n
                    and all(c in _HEX_DIGITS for c in text[start + 2:start + 4])
                    and text[start + 4] == "'"):
                return start + 4
            return -1
        if esc == "u":
            if (start + 6 < n
                    and all(c in _HEX_DIGITS for c in text[start + 2:start + 6])
                    and text[start + 6] == "'"):
                return start + 6
            return -1
        return start + 2 if start + 2 < n and text[start + 2] == "'" else -1
    return start + 1 if start + 1 < n and text[start + 1] == "'" else -1


# --------------------------------------------------------------------------
# Token scanning
# --------------------------------------------------------------------------

_NAME_STOP = set(" \t\r\n([{}]):,|;\"")


def _read_token(text, i):
    j, n = i, len(text)
    while j < n and text[j] not in _NAME_STOP:
        j += 1
    return text[i:j], j


def _read_decl_name(head, i):
    """Read a declaration name starting at `i`, handling Lean spelling variants.

    Names may be guillemet-escaped (``theorem «my theorem»``), may carry a
    ``_root_.`` prefix, and may be universe-instantiated (``foo.{u}``); the
    token reader stops at the ``{`` of a universe suffix, leaving a trailing
    ``.`` that is not part of the name. Returns ``(raw_name, next_idx)``.
    """
    prefix = ""
    if head.startswith("_root_.", i):
        prefix = "_root_."
        i += len("_root_.")
    if i < len(head) and head[i] == "«":
        j = head.find("»", i + 1)
        if j != -1:
            return prefix + head[i:j + 1], j + 1
    raw, j = _read_token(head, i)
    if raw.endswith(".") and j < len(head) and head[j] == "{":
        raw = raw[:-1]
    return prefix + raw, j


def _leaf_name(full):
    """The last dot-separated component of a full name, dot-aware of «...»."""
    if full.startswith("«") and full.endswith("»"):
        return full
    in_quotes = False
    leaf_start = 0
    for idx, ch in enumerate(full):
        if ch == "«":
            in_quotes = True
        elif ch == "»":
            in_quotes = False
        elif ch == "." and not in_quotes:
            leaf_start = idx + 1
    return full[leaf_start:]


def token_hits(line, word):
    """Columns where `word` occurs in `line` as a standalone Lean token.

    Accepts `_root_.<word>` as a root-qualified reference so `_root_.sorryAx`,
    `_root_.sorry`, and `_root_.native_decide` cannot bypass token boundaries.
    A universe instantiation suffix (``sorryAx.{0}``) is still the same token,
    so ``.{`` after the word counts as a boundary too.
    """
    hits = []
    for m in re.finditer(re.escape(word), line):
        s, e = m.start(), m.end()
        before = line[s - 1] if s > 0 else " "
        after = line[e] if e < len(line) else " "
        if before == "." and line[:s].endswith("_root_."):
            root_start = s - len("_root_.")
            root_before = line[root_start - 1] if root_start > 0 else " "
            if root_before.isalnum() or root_before in "_'.":
                continue
        elif before.isalnum() or before in "_'.":
            continue
        if after.isalnum() or after in "_'.":
            if not (after == "." and line[e:e + 2] == ".{"):
                continue
        hits.append(s)
    return hits


class Decl(object):
    __slots__ = ("kind", "name", "full", "line", "file", "private")

    def __init__(self, kind, name, full, line, file, private):
        self.kind = kind
        self.name = name
        self.full = full
        self.line = line
        self.file = file
        self.private = private


class FileScan(object):
    def __init__(self, rel):
        self.rel = rel
        self.decls = []
        self.namespaces = set()
        self.sorry = []
        self.native_decide = []
        self.decide = []
        self.sorryax = []
        self.axioms = []
        self.placeholders = []
        self.print_axioms = 0
        self.extern = 0


_MOD_RE = re.compile(r"^(%s)(?:\s+|$)" % "|".join(MODIFIERS))
_KIND_RE = re.compile(r"^(%s)\b\s*" % "|".join(DECL_KINDS))
_NS_RE = re.compile(r"^namespace\s+(\S+)\s*$")
_SECTION_RE = re.compile(r"^section(?:\s+(\S+))?\s*$")
_END_RE = re.compile(r"^end(?:\s+(\S+))?\s*$")
_MUTUAL_RE = re.compile(r"^mutual\s*$")
_ASSIGN_BODY_RE = re.compile(r":=\s*(\S+)")
_ATTR_EXTERN_RE = re.compile(r"\b(?:extern|implemented_by)\b")
_DECIDE_NATIVE_RE = re.compile(
    r"(?<![A-Za-z0-9_'.])(?:_root_\.)?decide(?:\s+[+-][A-Za-z_][A-Za-z0-9_]*)*\s+\+native(?![A-Za-z0-9_'])"
)
_SIG_ABORT_RE = re.compile(
    r"^(?:import|open|variable|universe|set_option|attribute|mutual|end|namespace|section|#)\b"
)


def _consume_attr_block(text, start, depth):
    """Advance from `start` through `[` / `]` brackets; return `(next_idx, depth, chunk)`."""
    i, n = start, len(text)
    while i < n and depth > 0:
        if text[i] == "[":
            depth += 1
        elif text[i] == "]":
            depth -= 1
        i += 1
    return i, depth, text[start:i]


def _strip_decl_prefix(head):
    """Strip leading `@[...]` attributes and modifiers from a Lean header."""
    mods = []
    attr_chunks = []
    while head:
        if head.startswith("@["):
            end, depth, chunk = _consume_attr_block(head, 2, 1)
            attr_chunks.append(chunk)
            if depth > 0:
                return "", mods, attr_chunks, depth
            head = head[end:].lstrip()
            continue
        m = _MOD_RE.match(head)
        if m:
            mods.append(m.group(1))
            head = head[m.end():].lstrip()
            continue
        break
    return head, mods, attr_chunks, 0


def _find_top_level_assign(line, initial_depth=0):
    """Return `(assign_idx_or_neg1, final_delim_depth)` for `:=` outside delimiters."""
    depth = initial_depth
    i, n = 0, len(line)
    while i < n:
        ch = line[i]
        if ch in "([{":
            depth += 1
        elif ch in ")]}":
            depth = max(0, depth - 1)
        elif depth == 0 and ch == ":" and i + 1 < n and line[i + 1] == "=":
            return i, depth
        i += 1
    return -1, depth


def _pop_scope(scopes, target):
    """Apply Lean `end` / `end Foo` / `end A.B` to `(kind, name)` scope stack."""
    if not scopes:
        return
    if not target:
        scopes.pop()
        return
    if target == "mutual":
        for k in range(len(scopes) - 1, -1, -1):
            if scopes[k][0] == "mutual":
                del scopes[k:]
                return
        return
    parts = [p for p in target.split(".") if p]
    if not parts:
        scopes.pop()
        return
    m = len(parts)
    for k in range(len(scopes) - m, -1, -1):
        if [scopes[k + j][1] for j in range(m)] == parts:
            del scopes[k:]
            return
    leaf = parts[-1]
    for k in range(len(scopes) - 1, -1, -1):
        if scopes[k][1] == leaf:
            del scopes[k:]
            return


def _check_assign_placeholder(scan, text_from_assign, line_no):
    """Check a `:= ...` tail for a placeholder body. Returns True if body is on next line."""
    tail = text_from_assign[2:].strip()
    if not tail:
        return True
    first = tail.split(None, 1)[0].rstrip(",;)]}")
    if first in PLACEHOLDER_BODIES:
        scan.placeholders.append(line_no)
    return False


def scan_source(rel, raw):
    """Scan one Lean file: comments stripped first, then namespaces and bans."""
    code = strip_comments(raw)
    scan = FileScan(rel)
    scopes = []
    pending_body = False
    in_proof_sig = False
    sig_delim_depth = 0
    attr_depth = 0
    pending_mods = []
    for line_no, line in enumerate(code.splitlines(), start=1):
        body = line.strip()
        if not body:
            continue
        _collect_bans(scan, body, line_no)
        if attr_depth > 0:
            end, attr_depth, chunk = _consume_attr_block(body, 0, attr_depth)
            if _ATTR_EXTERN_RE.search(chunk):
                scan.extern += 1
            if attr_depth > 0:
                continue
            body = body[end:].lstrip()
            if not body:
                continue
        if pending_body:
            # a theorem written as `theorem foo : T :=` with the body on the
            # next line: still the same claim, still checked
            pending_body = False
            if body.split(None, 1)[0].rstrip(",;)]}") in PLACEHOLDER_BODIES:
                scan.placeholders.append(line_no)
        head, mods, attr_chunks, new_attr_depth = _strip_decl_prefix(body)
        if pending_mods:
            mods = pending_mods + mods
            pending_mods = []
        for chunk in attr_chunks:
            if _ATTR_EXTERN_RE.search(chunk):
                scan.extern += 1
        if new_attr_depth > 0:
            attr_depth = new_attr_depth
            pending_mods = mods
            in_proof_sig = False
            sig_delim_depth = 0
            continue
        if not head:
            if mods:
                pending_mods = mods
            continue
        m = _NS_RE.match(head)
        if m:
            in_proof_sig = False
            sig_delim_depth = 0
            for part in m.group(1).split("."):
                if part:
                    scopes.append(("namespace", part))
            ns_parts = [nm for kind, nm in scopes if kind == "namespace" and nm]
            for k in range(1, len(ns_parts) + 1):
                scan.namespaces.add(".".join(ns_parts[:k]))
            continue
        m = _SECTION_RE.match(head)
        if m:
            in_proof_sig = False
            sig_delim_depth = 0
            sec_name = m.group(1) or ""
            if sec_name:
                for part in sec_name.split("."):
                    if part:
                        scopes.append(("section", part))
            else:
                scopes.append(("section", ""))
            continue
        m = _END_RE.match(head)
        if m:
            in_proof_sig = False
            sig_delim_depth = 0
            _pop_scope(scopes, m.group(1))
            continue
        if _MUTUAL_RE.match(head):
            in_proof_sig = False
            sig_delim_depth = 0
            scopes.append(("mutual", ""))
            continue
        m = _KIND_RE.match(head)
        if m:
            in_proof_sig = False
            sig_delim_depth = 0
            kind = m.group(1)
            raw_name, _ = _read_decl_name(head, m.end())
            if raw_name.startswith(":") or not raw_name or kind in ("instance", "example"):
                name = ""
                full = ""
            elif raw_name.startswith("_root_."):
                full = raw_name[len("_root_."):]
                name = _leaf_name(full) if full else ""
            else:
                name = raw_name
                ns_parts = [nm for sk, nm in scopes if sk == "namespace" and nm]
                full = ".".join([p for p in ns_parts + [name] if p])
            if kind == "axiom":
                scan.axioms.append((name or "<anonymous>", line_no))
            scan.decls.append(Decl(kind, name, full, line_no, rel, "private" in mods))
            if kind in KERNEL_KINDS:
                assign_idx, delim_depth = _find_top_level_assign(head)
                if assign_idx != -1:
                    pending_body = _check_assign_placeholder(scan, head[assign_idx:], line_no)
                else:
                    in_proof_sig = True
                    sig_delim_depth = delim_depth
            continue
        if in_proof_sig:
            if body.startswith("|") or _SIG_ABORT_RE.match(head):
                in_proof_sig = False
                sig_delim_depth = 0
            else:
                assign_idx, sig_delim_depth = _find_top_level_assign(body, sig_delim_depth)
                if assign_idx != -1:
                    in_proof_sig = False
                    sig_delim_depth = 0
                    pending_body = _check_assign_placeholder(scan, body[assign_idx:], line_no)
    for m in _DECIDE_NATIVE_RE.finditer(code):
        scan.native_decide.append(code.count("\n", 0, m.start()) + 1)
    scan.native_decide.sort()
    return scan, code


def _collect_bans(scan, body, line_no):
    """Record banned tokens found in one already-stripped line."""
    for word, bucket in (
        ("native_decide", "native_decide"),
        ("sorryAx", "sorryax"),
        ("sorry", "sorry"),
        ("decide", "decide"),
    ):
        # token boundaries mean `decide` cannot match the tail of
        # `native_decide`, and `sorry` cannot match inside `sorryAx`
        for _col in token_hits(body, word):
            getattr(scan, bucket).append(line_no)
    if body.startswith("#print axioms"):
        scan.print_axioms += 1


def _is_proof_head(body):
    head, _mods, _attrs, depth = _strip_decl_prefix(body.strip())
    if depth > 0:
        return False
    m = _KIND_RE.match(head)
    return bool(m and m.group(1) in KERNEL_KINDS)


def discover_lean_files(root):
    files = []
    for dirpath, dirnames, filenames in os.walk(root):
        dirnames[:] = [d for d in dirnames if d not in (".lake", ".git", "node_modules", ".venv")]
        for fn in filenames:
            if fn.endswith(".lean"):
                files.append(os.path.join(dirpath, fn))
    return sorted(files)


def census(root):
    """All static measurements, before anyone claims them in prose."""
    files = discover_lean_files(root)
    scans = {}
    for path in files:
        rel = os.path.relpath(path, root).replace(os.sep, "/")
        with open(path, "r", encoding="utf-8") as fh:
            raw = fh.read()
        scans[rel], _code = scan_source(rel, raw)
    decls = []
    for rel in sorted(scans):
        decls.extend(scans[rel].decls)
    counts = {
        "lean_files": len(files),
        "theorem_count": sum(1 for d in decls if d.kind == "theorem"),
        "lemma_count": sum(1 for d in decls if d.kind == "lemma"),
        "other_decl_count": sum(1 for d in decls if d.kind not in KERNEL_KINDS),
        "private_decls": sum(1 for d in decls if d.private),
        "public_kernel_decls": sum(
            1 for d in decls if d.kind in KERNEL_KINDS and not d.private and d.full
        ),
        "sorry_in_code": sum(len(s.sorry) for s in scans.values()),
        "native_decide_in_code": sum(len(s.native_decide) for s in scans.values()),
        "user_axioms": sum(len(s.axioms) for s in scans.values()),
        "placeholders": sum(len(s.placeholders) for s in scans.values()),
    }
    names = set()
    for d in decls:
        if d.full:
            names.add(d.full)
            names.add(d.name)
    detail = {
        "sorry_lines": [(rel, ln) for rel, s in sorted(scans.items()) for ln in s.sorry],
        "native_decide_lines": [(rel, ln) for rel, s in sorted(scans.items()) for ln in s.native_decide],
        "decide_lines": [(rel, ln) for rel, s in sorted(scans.items()) for ln in s.decide],
        "sorryax_lines": [(rel, ln) for rel, s in sorted(scans.items()) for ln in s.sorryax],
        "axiom_lines": [(rel, nm, ln) for rel, s in sorted(scans.items()) for nm, ln in s.axioms],
        "placeholder_lines": [(rel, ln) for rel, s in sorted(scans.items()) for ln in s.placeholders],
        "print_axioms_in_sources": sum(s.print_axioms for s in scans.values()),
        "extern_decls": sum(s.extern for s in scans.values()),
    }
    return {
        "root": root,
        "files": files,
        "scans": scans,
        "decls": decls,
        "names": names,
        "namespaces": {ns for s in scans.values() for ns in s.namespaces},
        "counts": counts,
        "public_kernel": [d for d in decls if d.kind in KERNEL_KINDS and not d.private and d.full],
        "detail": detail,
    }


# --------------------------------------------------------------------------
# Gates
# --------------------------------------------------------------------------


def static_violations(root, c):
    v = []
    counts = c["counts"]
    detail = c["detail"]
    if not counts["lean_files"]:
        return ["no .lean files under %s — the gate would be certifying nothing" % root]
    for rel, ln in detail["sorry_lines"]:
        v.append("%s:%d: `sorry` in executable code" % (rel, ln))
    for rel, ln in detail["sorryax_lines"]:
        v.append("%s:%d: `sorryAx` term — an admitted proof spelled out" % (rel, ln))
    for rel, ln in detail["native_decide_lines"]:
        v.append("%s:%d: `native_decide` is banned (CLAUDE.md hard rule 6)" % (rel, ln))
    for rel, nm, ln in detail["axiom_lines"]:
        v.append("%s:%d: user `axiom` declaration `%s` (CLAUDE.md hard rule 1)" % (rel, ln, nm))
    for rel, ln in detail["placeholder_lines"]:
        v.append("%s:%d: TN placeholder body on a theorem (CLAUDE.md hard rule 2)" % (rel, ln))
    return v


#: Vocabulary that is Lean/Mathlib plumbing rather than a citation of this
#: corpus, so a README mention of it is not a soundness claim about a name.
NON_CITATION_WORDS = frozenset(ALLOWED_AXIOMS) | frozenset((
    "sorry",
    "sorryAx",
    "native_decide",
    "decide",
    "axiom",
    "theorem",
    "lemma",
    "def",
    "structure",
    "instance",
    "namespace",
    "lake",
    "lean",
    "Mathlib",
))

#: Top-level name components owned by a dependency, not by this corpus.
EXTERNAL_ROOTS = ("Mathlib", "Lean", "Std", "Init", "Batteries", "Aesop")

_CITATION_SHAPE = re.compile(r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*\Z")
_FILE_SUFFIX = re.compile(r"\.(md|lean|py|json|yml|yaml|toml|txt)\Z")
_PRINT_AXIOMS_CITE_RE = re.compile(r"#print\s+axioms\s+([A-Za-z_][A-Za-z0-9_.']*)")
_CENSUS_BEGIN_RE = re.compile(r"^[ \t]*(?:#[ \t]*)?%s[ \t]*$" % re.escape(CENSUS_BEGIN), re.M)
_CENSUS_END_RE = re.compile(r"^[ \t]*(?:#[ \t]*)?%s[ \t]*$" % re.escape(CENSUS_END), re.M)


def readme_citations(readme_text):
    """Corpus names README.md cites as theorem-level claims.

    Anything backticked that is identifier-shaped and carries a `_` or a `.`
    is treated as a citation: in this corpus those are exactly the shapes
    theorem, lemma, calibration-field and namespace-qualified names have. A
    citation that no longer resolves means the README (and the blog page built
    from it) is asserting a receipt the compiler no longer issues.
    """
    cites = []
    for tok in re.findall(r"`([^`\n]+)`", readme_text):
        if not _CITATION_SHAPE.match(tok):
            continue
        if "/" in tok or tok.startswith(".") or tok.endswith("."):
            continue
        if _FILE_SUFFIX.search(tok):
            continue
        if tok in NON_CITATION_WORDS or tok in CENSUS_KEYS:
            continue
        if tok.split(".")[0] in EXTERNAL_ROOTS:
            continue
        if "_" not in tok and "." not in tok:
            continue
        if tok not in cites:
            cites.append(tok)
    for m in _PRINT_AXIOMS_CITE_RE.finditer(readme_text):
        name = m.group(1).rstrip(".")
        if name and name not in cites:
            cites.append(name)
    return cites


def typed_names(c):
    """Every identifier the corpus itself spells as `name : Type`.

    Structure fields and binders are what the calibration prose cites
    (`H_min`, `L_non`), so they belong in the resolution universe even though
    they are not declarations.
    """
    names = set()
    for path in c["files"]:
        with open(path, "r", encoding="utf-8") as fh:
            code = strip_comments(fh.read())
        for m in re.finditer(r"(?<![A-Za-z0-9_'])([A-Za-z_][A-Za-z0-9_']*)\s*:", code):
            names.add(m.group(1))
    return names


def citation_universe(c, extra=None):
    u = set(c["names"])
    u |= typed_names(c)
    u |= set(c.get("namespaces", ()))
    if extra:
        u |= set(extra)
    return u


def citation_resolves(tok, universe, full_names):
    """Does a README citation name a live thing in this corpus?

    An undotted citation may be a declaration leaf or a typed name. A dotted
    one must match the tail of a real full name, so `FirmCashFlow.margin_...`
    resolves against `Economy.FirmCashFlow.margin_...` while a made-up
    namespace prefix does not.
    """
    if tok in universe:
        return True
    if "." not in tok:
        return False
    parts = tok.split(".")
    for nm in full_names:
        nm_parts = nm.split(".")
        if len(nm_parts) >= len(parts) and nm_parts[-len(parts):] == parts:
            return True
    return False


def _locate_census_block(text):
    """Locate the single line-anchored audit-census block in `text`.

    Returns `(status, seg_or_reason, span_or_None)` where `status` is one of
    `"ok"`, `"absent"`, or `"malformed"`.
    """
    begins = list(_CENSUS_BEGIN_RE.finditer(text))
    ends = list(_CENSUS_END_RE.finditer(text))
    if not begins and not ends:
        return "absent", None, None
    if len(begins) != 1 or len(ends) != 1:
        return (
            "malformed",
            "expected exactly one `%s` and one `%s` marker (found %d begin, %d end)"
            % (CENSUS_BEGIN, CENSUS_END, len(begins), len(ends)),
            None,
        )
    b, e = begins[0], ends[0]
    if b.end() > e.start():
        return (
            "malformed",
            "`%s` appears before `%s`" % (CENSUS_END, CENSUS_BEGIN),
            None,
        )
    return "ok", text[b.end():e.start()], (b.start(), e.end())


def _parse_census_segment(seg):
    """Parse key/value pairs inside a census segment, returning `(dict, problems)`."""
    out = {}
    problems = []
    for raw_line in seg.splitlines():
        stripped = raw_line.strip()
        if not stripped or stripped.startswith("#"):
            continue
        clean = stripped.strip("`").strip()
        if ":" not in clean:
            problems.append("README census contains malformed line %r" % stripped)
            continue
        key, val = clean.split(":", 1)
        key = key.strip()
        # a key the gate does not know is still a claim the README is making,
        # so it is returned and reported, not silently dropped
        if not re.match(r"[A-Za-z_][A-Za-z0-9_]*\Z", key):
            problems.append("README census contains malformed key %r" % key)
            continue
        if key in out:
            problems.append("README census defines duplicate key `%s`" % key)
            continue
        out[key] = val.strip()
    return out, problems


def parse_census_block(text):
    """The dict inside the audit-census block, or None when absent/malformed."""
    status, seg, _span = _locate_census_block(text)
    if status != "ok":
        return None
    block, _problems = _parse_census_segment(seg)
    return block


def readme_expected(c, cites):
    exp = dict(c["counts"])
    exp["theorem_citations"] = len(cites)
    exp["allowed_axioms"] = ", ".join(ALLOWED_AXIOMS)
    return exp


def readme_violations(root, c, readme_text=None):
    path = os.path.join(root, "README.md")
    if readme_text is None:
        if not os.path.isfile(path):
            return ["README.md is missing — its soundness claims cannot be audited"]
        with open(path, "r", encoding="utf-8") as fh:
            readme_text = fh.read()
    status, seg_or_reason, _span = _locate_census_block(readme_text)
    if status == "absent":
        return [
            "README.md has no `%s` census block: its soundness claims are unpinned "
            "prose that no CI step can check" % CENSUS_BEGIN
        ]
    if status == "malformed":
        return ["README.md has a malformed `%s` census block: %s"
                % (CENSUS_BEGIN, seg_or_reason)]
    block, problems = _parse_census_segment(seg_or_reason)
    cites = readme_citations(readme_text)
    exp = readme_expected(c, cites)
    universe = citation_universe(c)
    full_names = sorted({d.full for d in c["decls"] if d.full})
    v = list(problems)
    for key in CENSUS_KEYS:
        if key not in block:
            v.append("README census is missing key `%s`" % key)
        elif block[key] != str(exp[key]):
            v.append("README census `%s` says %r, the corpus measures %r" % (key, block[key], exp[key]))
    for extra in sorted(set(block) - set(CENSUS_KEYS)):
        v.append("README census carries unknown key `%s` which the gate cannot check" % extra)
    for name in cites:
        if citation_resolves(name, universe, full_names):
            continue
        v.append("README cites `%s`, but no such declaration exists in the corpus" % name)
    if not cites:
        v.append("README cites no theorems at all — the receipts section is gone")
    return v


# --------------------------------------------------------------------------
# Forecast-table parity
# --------------------------------------------------------------------------
#
# `forecasts/forecast_table.md` is a published carrier: its receipts cite
# declarations by file AND line. Name-only citations (what the README uses)
# drift only when a declaration is renamed; line citations drift when ANY
# line is inserted above the target, which is every ordinary edit. Measured
# at d5fdebc: all thirteen numbered citations in the table pointed at prose
# or unrelated tactic lines, and no gate noticed, because nothing checked
# this file. The parity below decides each citation against the compiler-
# adjacent census (declaration file + line), never against a text guess.

FORECAST_REL = os.path.join("forecasts", "forecast_table.md")
_FORECAST_CITE_RE = re.compile(r"`((?:Economy(?:/[A-Za-z0-9_]+)*)\.lean):([0-9]+)`")
_FORECAST_ANY_CITE_RE = re.compile(r"`((?:Economy(?:/[A-Za-z0-9_]+)*)\.lean)(?::([0-9]+))?`")
_MD_TOKEN_RE = re.compile(r"`([A-Za-z_][A-Za-z0-9_.']*)`")
_MD_PARAGRAPH_STOP_RE = re.compile(r"^\s*$|^#|^\s*\|")
_MD_LIST_ITEM_RE = re.compile(r"^\s*(?:[-*+]|\d+[.)])\s")


def _decl_name_variants(d):
    """Leaf, full name, and every namespace-qualified suffix of `d`."""
    variants = set()
    if d.name:
        variants.add(d.name)
    if d.full:
        parts = d.full.split(".")
        for k in range(len(parts)):
            variants.add(".".join(parts[k:]))
    return variants


def _forecast_citations(md_text, numbered_only=False):
    """Extract numbered (and optionally unnumbered) file citations with context tokens."""
    lines = md_text.splitlines()
    rx = _FORECAST_CITE_RE if numbered_only else _FORECAST_ANY_CITE_RE
    out = []
    fence_char = None
    fence_len = 0
    for i, line in enumerate(lines):
        if fence_char is None:
            m_open = _MD_FENCE_OPEN_RE.match(line)
            if m_open and not (m_open.group(1)[0] == "`" and "`" in m_open.group(2)):
                fence_char = m_open.group(1)[0]
                fence_len = len(m_open.group(1))
                continue
        else:
            m_close = _MD_FENCE_CLOSE_RE.match(line)
            if m_close and m_close.group(1)[0] == fence_char and len(m_close.group(1)) >= fence_len:
                fence_char = None
                fence_len = 0
            continue
        prev_end = 0
        for m in rx.finditer(line):
            segment = line[prev_end:m.start()]
            toks = [t for t in _MD_TOKEN_RE.findall(segment)
                    if "/" not in t and not t.endswith(".lean")]
            # Only walk upward for the first citation on a non-bullet continuation line.
            if not toks and prev_end == 0 and not _MD_LIST_ITEM_RE.match(line):
                j = i - 1
                while not toks and j >= 0 and not _MD_PARAGRAPH_STOP_RE.search(lines[j]) \
                        and not _FORECAST_ANY_CITE_RE.search(lines[j]):
                    toks = [t for t in _MD_TOKEN_RE.findall(lines[j])
                            if "/" not in t and not t.endswith(".lean")]
                    if _MD_LIST_ITEM_RE.match(lines[j]):
                        break
                    j -= 1
            cited_line = int(m.group(2)) if m.group(2) is not None else None
            out.append((i + 1, m.group(1), cited_line, toks))
            prev_end = m.end()
    return out


def forecast_citation_contexts(md_text):
    """Every numbered citation in the table, with the names around it.

    Returns [(md_line, rel_file, cited_line, [tokens, ...]), ...]. Tokens
    are identifier-shaped backticked names: those between the previous citation
    and this citation on the same line come first — preventing an earlier
    citation on the same line from masking a broken later one — and when a
    wrapped citation on a continuation line carries none on its own line, the
    walk goes up to the nearest line with any tokens, stopping at a blank line,
    heading, table row, list boundary, or another citation so context cannot
    leak between receipts.
    """
    return _forecast_citations(md_text, numbered_only=True)


def forecast_violations(root, c, md_text=None):
    """Do the published forecast table's file[:line] receipts still point true?

    A numbered citation passes when the census measures one of its context
    names as a declaration on the cited line of the cited file. An unnumbered
    file citation with context names passes when one of those names is declared
    in the cited file. Every failure says where the named declaration actually
    lives, because that is the repair the next editor needs. An absent table is
    not a violation: the gate pins citations the repository publishes, and
    certifies nothing about a carrier it has removed.
    """
    path = os.path.join(root, FORECAST_REL)
    if md_text is None:
        if not os.path.isfile(path):
            return []
        with open(path, "r", encoding="utf-8") as fh:
            md_text = fh.read()
    live = {}       # (file, line) -> names declared there
    in_file = {}    # file -> names declared anywhere in that file
    where = {}      # name -> [(file, line), ...]
    for d in c["decls"]:
        here = live.setdefault((d.file, d.line), set())
        file_names = in_file.setdefault(d.file, set())
        for nm in _decl_name_variants(d):
            here.add(nm)
            file_names.add(nm)
            where.setdefault(nm, []).append((d.file, d.line))
    files = {d.file for d in c["decls"]}
    v = []
    for md_line, rel, cited, toks in _forecast_citations(md_text, numbered_only=False):
        if rel not in files:
            v.append("%s:%d cites %s, which holds no Lean declarations"
                     % (FORECAST_REL, md_line, rel))
            continue
        if cited is None:
            if not toks or any(t in in_file.get(rel, ()) for t in toks):
                continue
            home = None
            for t in toks:
                homes = where.get(t)
                if homes:
                    home = (t, homes[0])
                    break
            if home is None:
                v.append("%s:%d cites %s for `%s`, none of which is a live declaration"
                         % (FORECAST_REL, md_line, rel, "` or `".join(toks)))
            else:
                name, (hfile, hline) = home
                v.append("%s:%d cites `%s` in %s, but the corpus measures it at %s:%d"
                         % (FORECAST_REL, md_line, name, rel, hfile, hline))
            continue
        if any(t in live.get((rel, cited), ()) for t in toks):
            continue
        if not toks:
            v.append("%s:%d cites %s:%d with no named declaration in its context"
                     % (FORECAST_REL, md_line, rel, cited))
            continue
        home = None
        for t in toks:
            homes = where.get(t)
            if not homes:
                continue
            same_file = [h for h in homes if h[0] == rel]
            home = (t, same_file[0] if same_file else homes[0])
            break
        if home is None:
            v.append("%s:%d cites %s:%d for `%s`, none of which is a live declaration"
                     % (FORECAST_REL, md_line, rel, cited, "` or `".join(toks)))
            continue
        name, (hfile, hline) = home
        v.append("%s:%d cites `%s` at %s:%d, but the corpus measures it at %s:%d"
                 % (FORECAST_REL, md_line, name, rel, cited, hfile, hline))
    return v


CI_CHECK_TOKENS = (
    ("audit_axioms.py", "the axiom gate never runs in CI"),
    ("--check", "CI does not run the static gate"),
    ("--verify-kernel", "CI never asks the kernel what an axiom profile is"),
)


# Commands whose exit status decides soundness. The shell-shape checks below
# bite on these only: a `|| true` next to a gate command swallows a verdict,
# while the same idiom on a `git fetch` retry is just a retry, and flagging
# that would turn another lane's step into a false red on this gate.
GATE_COMMANDS = (
    "audit_axioms.py",
    "native_decide_census.py",
    "lake build",
    "lake exe cache get",
    "-m unittest",
    "pytest",
    "make proof",
)


def is_gate_step(step):
    return any(marker in step for marker in GATE_COMMANDS)


def ci_path_of(root):
    return os.path.join(root, ".github", "workflows", "ci.yml")


def strip_yaml_comments(text):
    """Drop whole-line YAML/shell comments so prose cannot trip token checks.

    A comment that merely *mentions* `lake exe cache get` must not be mistaken
    for a call of it, so every gate below runs against the comment-free text.
    Kept line-for-line so a violation's line number still matches the file.
    """
    out = []
    for line in text.splitlines(keepends=True):
        stripped = line.lstrip()
        if stripped.startswith("#"):
            out.append("\n" if line.endswith("\n") else "")
        else:
            out.append(line)
    return "".join(out)


_BLOCK_SCALAR_RE = re.compile(r":\s*[|>](?:[+-][1-9]?|[1-9][+-]?)?\s*(?:#.*)?$")
_RUN_KEY_RE = re.compile(r"^([ \t]*)(?:-[ \t]+)?run:[ \t]*(.*)$")
_STEP_ITEM_RE = re.compile(r"^([ \t]*)-(?:[ \t]+(.*)|[ \t]*)$")
_STEPS_KEY_RE = re.compile(r"^([ \t]*)steps:[ \t]*(?:#.*)?$")
_TIMEOUT_KEY_RE = re.compile(
    r"^[ \t]*(?:-[ \t]+)?timeout-minutes:[ \t]*([1-9][0-9]*)[ \t]*(?:#.*)?$",
    re.M,
)
_CONTINUE_ON_ERROR_RE = re.compile(
    r"^[ \t]*(?:-[ \t]+)?continue-on-error:[ \t]*['\"]?(?:true|yes)['\"]?[ \t]*(?:#.*)?$",
    re.M | re.I,
)
_RM_RF_RE = re.compile(
    r"\brm\b[^\n;&|]*(?:-[A-Za-z]*r[A-Za-z]*f[A-Za-z]*|-[A-Za-z]*f[A-Za-z]*r[A-Za-z]*"
    r"|(?:-[A-Za-z]*r[A-Za-z]*|--recursive)\s+(?:-[A-Za-z]*f[A-Za-z]*|--force)"
    r"|(?:-[A-Za-z]*f[A-Za-z]*|--force)\s+(?:-[A-Za-z]*r[A-Za-z]*|--recursive))"
)
_OR_SWALLOW_RE = re.compile(r"\|\|\s*(true\b|:(?=\s|$|[;&|)]))")
_CHECKOUT_USES_RE = re.compile(r"^[ \t]*(?:-[ \t]+)?uses:[ \t]*['\"]?actions/checkout\b", re.M)
_PERSIST_FALSE_RE = re.compile(r"^[ \t]*persist-credentials:[ \t]*false\b", re.M)
_CLEAN_FALSE_RE = re.compile(r"^[ \t]*clean:[ \t]*false\b", re.M)


def _step_label(block):
    label = re.search(r"-?\s*name:\s*(.+)", block)
    return label.group(1).strip()[:70] if label else block.splitlines()[0].strip()[:70]


def _logical_lines(text):
    """Physical lines joined across shell backslash continuations.

    A gate command wrapped with a trailing ``\\`` (the shape ``ci.yml`` uses
    for its own kernel invocation) is one shell command, so a ``|| true`` or
    ``rm -rf`` hiding on the continuation line must be judged together with
    the line that carries the gate marker. Returns ``(start_line, joined)``
    pairs where the join collapses each continuation onto one space-separated
    line, which preserves multi-word markers such as ``lake build``.
    """
    out = []
    parts = []
    start = 1

    def flush():
        if parts:
            out.append((start, " ".join(p.strip() for p in parts)))

    for num, line in enumerate(text.splitlines(), start=1):
        if not parts:
            start = num
        stripped = line.rstrip()
        trailing = len(stripped) - len(stripped.rstrip("\\"))
        if trailing % 2 == 1:
            parts.append(stripped[:-1])
        else:
            parts.append(line)
            flush()
            parts = []
    flush()
    return out


def ci_violations(root, text=None):
    path = ci_path_of(root)
    if text is None:
        if not os.path.isfile(path):
            return [".github/workflows/ci.yml is missing — nothing enforces the invariant"]
        with open(path, "r", encoding="utf-8") as fh:
            text = fh.read()
    text = strip_yaml_comments(text)
    blocks = step_blocks(text)
    steps = run_steps(text)
    all_runs = "\n".join(steps)
    v = []
    for token, why in CI_CHECK_TOKENS:
        if token not in all_runs:
            v.append("ci.yml: %s (missing token %r)" % (why, token))
    for _num, line in _logical_lines(text):
        if _RM_RF_RE.search(line) and ("cache" in line or ".lake/packages" in line):
            v.append("ci.yml: destructive cache command writes through symlinks: %s" % line.strip())
    # `|| true` / `|| :` is only a swallowed verdict when the command it guards is one
    # that decides soundness; `git fetch ... || true` is a retry.
    for num, line in _logical_lines(text):
        m_or = _OR_SWALLOW_RE.search(line)
        if m_or and is_gate_step(line):
            v.append("ci.yml:%d: `|| %s` swallows a gate failure: %s"
                     % (num, m_or.group(1), line.strip()[:90]))
    if _CONTINUE_ON_ERROR_RE.search(text):
        v.append("ci.yml: continue-on-error makes the audit advisory")
    if "lake exe cache get" in all_runs and not cache_get_guarded(text):
        v.append(
            "ci.yml: `lake exe cache get` runs without a symlink preflight; when "
            ".lake/packages/* are symlinks it writes through into the machine-wide cache"
        )
    # Invisible to every other check here: the cache call lives inside the
    # action, so no preflight written in this file can guard it.
    if "leanprover/lean-action" in text:
        v.append(
            "ci.yml: leanprover/lean-action calls `lake exe cache get` inside "
            "the action, where no preflight in this file can guard it: on this "
            "estate that writes through the machine-wide Mathlib cache, and it "
            "burned the whole job ceiling in run 43527300771. Build in a step "
            "that probes .lake/packages first."
        )
    # On self-hosted Lean runners sharing one workspace across jobs and runs,
    # default `actions/checkout` (`clean: true`) runs `git clean -ffdx` and
    # wipes `.lake/build` and `.lake/packages` on every job — forcing a cold
    # rebuild of all 29 modules that hit the 600s build cap on twelve straight
    # runs (44992534963..46215126672). Every checkout step must set both
    # `persist-credentials: false` and `clean: false`.
    checkout_blocks = [b for b in blocks if _CHECKOUT_USES_RE.search(b)]
    if not checkout_blocks and not _PERSIST_FALSE_RE.search(text):
        v.append("ci.yml: actions/checkout must not persist credentials")
    for block in checkout_blocks:
        if not _PERSIST_FALSE_RE.search(block):
            v.append("ci.yml: actions/checkout must not persist credentials: %s"
                     % _step_label(block))
        if not _CLEAN_FALSE_RE.search(block):
            v.append(
                "ci.yml: actions/checkout without `clean: false` runs "
                "`git clean -ffdx` and wipes .lake/build on every job: %s"
                % _step_label(block)
            )
    if not _TIMEOUT_KEY_RE.search(text):
        v.append("ci.yml: no timeout-minutes, so a wedged build pins the runner")
    if "--verify-kernel" in all_runs and "--slot-wait" not in all_runs \
            and "--no-slot" not in all_runs:
        v.append(
            "ci.yml: the kernel pass takes no stance on the build slot. On the "
            "estate runner give it --slot-wait, or a host busy with other lanes' "
            "builds makes the gate red for queueing; off-estate, --no-slot says "
            "there is no slot table to ask."
        )
    for step in steps:
        if not is_gate_step(step):
            continue
        non_empty = [ln for ln in step.splitlines() if ln.strip()]
        if len(non_empty) > 1 and "set -euo pipefail" not in step:
            v.append("ci.yml: multi-line gate step without `set -euo pipefail`, so a "
                     "failing command before the last one is not fatal: %s" % non_empty[0][:60])
        # Backticks inside double quotes are still command substitution in bash,
        # so a "we are skipping this" message can quietly run the very command
        # the step exists to guard.
        for m in re.finditer(r'"[^"\n]*`[^"\n]*"', step):
            v.append("ci.yml: backticks inside a double-quoted string execute as a "
                     "command: %s" % m.group(0).strip()[:80])

    # A ceiling on the JOB is not a ceiling on a STEP. Cancellation is a
    # job-level act: when run 43547320929's cache step ran past the 45-minute
    # job bound the whole job concluded `cancelled`, every step after it was
    # `skipped`, and the repository had no verdict at all -- the fourth such run
    # in a row. A step that runs a soundness-deciding command must carry its own
    # `timeout-minutes` so it reports its own name and the run keeps the
    # verdicts of the steps that already passed.
    for block in blocks:
        block_runs = "\n".join(_extract_run_bodies(block))
        if not is_gate_step(block_runs):
            continue
        if _TIMEOUT_KEY_RE.search(block):
            continue
        v.append("ci.yml: gate step has no step-level timeout-minutes, so a slow "
                 "command here is cancelled by the job ceiling and discards the "
                 "verdicts of every other step: %s" % _step_label(block))
    # And the kernel pass's third answer must be named in the workflow: a run
    # that could not ask the kernel is a retry, not an indictment of 80 theorems.
    for block in blocks:
        block_runs = "\n".join(_extract_run_bodies(block))
        if "audit_axioms.py" not in block_runs or "--verify-kernel" not in block_runs:
            continue
        if not re.search(r"(?:-eq|==)\s*['\"]?75\b|\b75\s*(?:-eq|==)", block_runs):
            v.append("ci.yml: the kernel gate does not name exit 75. A kernel pass "
                     "that could not ask every declaration on a busy host is "
                     "incomplete, and a reader must be able to tell that apart "
                     "from the kernel answering and finding something wrong.")
    return v


def _line_indent(line):
    return len(line) - len(line.lstrip(" "))


def step_blocks(text):
    """The YAML step blocks across all jobs, in file order.

    Indentation-aware textual parser (no pyyaml dependency): finds every
    `steps:` sequence regardless of indent depth or leading step key
    (`- name:`, `- uses:`, `- run:`, `- id:`, `- if:`, bare `-`), and keeps
    multi-line block scalars (`run: |`, `|-`, `>`, etc.) intact so lines inside
    shell scripts cannot split a step.
    """
    blocks = []
    in_steps = False
    steps_indent = -1
    step_indent = None
    cur = None
    in_scalar = False
    scalar_key_indent = -1
    scalar_content_indent = None

    def flush():
        nonlocal cur
        if cur:
            blocks.append("\n".join(cur))
            cur = None

    for line in text.splitlines():
        stripped = line.strip()
        if not stripped:
            if cur is not None:
                cur.append(line)
            continue
        indent = _line_indent(line)
        if in_scalar:
            if scalar_content_indent is None:
                if indent > scalar_key_indent:
                    scalar_content_indent = indent
                    cur.append(line)
                    continue
                in_scalar = False
            else:
                if indent >= scalar_content_indent:
                    cur.append(line)
                    continue
                in_scalar = False

        if in_steps:
            m_item = _STEP_ITEM_RE.match(line)
            if indent < steps_indent or (indent == steps_indent and not m_item):
                flush()
                in_steps = False
                step_indent = None
            elif m_item and (step_indent is None or indent == step_indent):
                flush()
                step_indent = indent
                cur = [line]
                rest = (m_item.group(2) or "").strip()
                if rest and _BLOCK_SCALAR_RE.search(rest):
                    in_scalar = True
                    scalar_key_indent = line.index(rest[0], indent + 1)
                    scalar_content_indent = None
                continue
            elif cur is not None:
                cur.append(line)
                if _BLOCK_SCALAR_RE.search(line):
                    in_scalar = True
                    scalar_key_indent = indent
                    scalar_content_indent = None
                continue

        m_steps = _STEPS_KEY_RE.match(line)
        if m_steps:
            flush()
            in_steps = True
            steps_indent = len(m_steps.group(1))
            step_indent = None
            in_scalar = False
            scalar_content_indent = None

    flush()
    return blocks


def _extract_run_bodies(text):
    """Extract every `run:` command body (multi-line block scalar or single-line)."""
    bodies = []
    lines = text.splitlines()
    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        m = _RUN_KEY_RE.match(line)
        if not m:
            i += 1
            continue
        val = m.group(2).strip()
        key_col = line.index("run:", len(m.group(1)))
        if re.match(r"^[|>](?:[+-][1-9]?|[1-9][+-]?)?(?:\s+#.*)?$", val):
            # An explicit indentation indicator (`|2`) fixes the content
            # indent at key_col + digit; letting the first line set it instead
            # would end the block early at any less-indented content line.
            indicator = re.search(r"[1-9]", val)
            content_indent = (key_col + int(indicator.group(0))
                              if indicator else None)
            i += 1
            chunk = []
            while i < n:
                sub = lines[i]
                if not sub.strip():
                    chunk.append("")
                    i += 1
                    continue
                sub_indent = _line_indent(sub)
                if content_indent is None:
                    if sub_indent <= key_col:
                        break
                    content_indent = sub_indent
                elif sub_indent < content_indent:
                    break
                chunk.append(sub[content_indent:])
                i += 1
            while chunk and not chunk[-1]:
                chunk.pop()
            if chunk:
                bodies.append("\n".join(chunk) + "\n")
            continue
        if val:
            if val[0] in ("'", '"') and len(val) >= 2 and val[-1] == val[0]:
                val = val[1:-1]
            bodies.append(val)
        else:
            # A plain scalar may live on the line(s) after a bare `run:` key;
            # those lines are still this step's command, not a new key, as
            # long as they are indented deeper than the key itself.
            j = i + 1
            while j < n and not lines[j].strip():
                j += 1
            if j < n and _line_indent(lines[j]) > key_col:
                content_indent = _line_indent(lines[j])
                chunk = []
                while j < n:
                    sub = lines[j]
                    if not sub.strip():
                        chunk.append("")
                        j += 1
                        continue
                    if _line_indent(sub) <= key_col:
                        break
                    chunk.append(sub[min(content_indent, _line_indent(sub)):])
                    j += 1
                while chunk and not chunk[-1]:
                    chunk.pop()
                if chunk:
                    bodies.append("\n".join(chunk) + "\n")
                i = j
                continue
        i += 1
    return bodies


def cache_get_guarded(text):
    """True when no `lake exe cache get` can run against a symlinked prefix.

    Two shapes are protected inside the SAME step's `run:` body:
    1. Symlink preflight (`[ -L ... ]` plus a `LINKED` guard).
    2. `scripts/warm_cache.py` bind/refusal guard.

    A fetch inside a step whose guard only appears in `- name:` (not in `run:`),
    or a fetch outside any step's `run:` body, is unprotected.
    """
    blocks = step_blocks(text)
    guarded_count = 0
    for block in blocks:
        block_runs = "\n".join(_extract_run_bodies(block))
        hits = block_runs.count("lake exe cache get")
        if not hits:
            continue
        upper = block_runs.upper()
        probed = re.search(r"\[\s*-L\s", block_runs) and "LINKED" in upper
        bound = "WARM_CACHE.PY" in upper
        if not (probed or bound):
            return False
        guarded_count += hits
    all_runs = "\n".join(_extract_run_bodies(text))
    total_run_hits = all_runs.count("lake exe cache get")
    if total_run_hits == 0:
        return "lake exe cache get" not in text
    return guarded_count == total_run_hits


def run_steps(text):
    return _extract_run_bodies(text)


# --------------------------------------------------------------------------
# Assistant-guide and prose-doc contract
# --------------------------------------------------------------------------
#
# CLAUDE.md is not the page a reader arrives at from the blog — README.md is.
# It is the operating manual an AI assistant reads before it touches a proof,
# and an assistant reads it RAW, so every command it spells is a command that
# gets run and every name it spells is a name someone edits. Measured at
# aeeca347 (origin/main, 2026-11-20), two classes of rot sat in that surface
# with nothing watching:
#
#   * `CLAUDE.md:22` told the reader to run `lake build economy`. The corpus
#     declares ONE library, `Economy` (`lakefile.toml`: `defaultTargets =
#     ["Economy"]`, `[[lean_lib]] name = "Economy"`), and both `make build`
#     and the CI "Build corpus" step say `lake build Economy`. Lake resolves a
#     bare name as a TARGET and `@name` as a package (`lake help build`:
#     "`a` default facet(s) of target `a`; `@a` default target(s) of package
#     `a`"), and target names are case-sensitive, so the guide's own headline
#     build command is an unknown-target error. This lane could not confirm it
#     by running it: the compile gate refused with rc 76
#     (`compiler_units_uninspectable_at_cap:census_instrument_fault:probe_rc_255`)
#     on a host at load1 67, and seat law is to report a gate refusal, never
#     compile around it. The defect therefore rests on the two files the leg
#     reads (the guide's claim, the lakefile's declaration) and Lake's own
#     printed grammar — which is exactly the evidence the leg uses, so no
#     compiler is needed to keep it from coming back.
#   * Ten lines of CLAUDE.md and five of README.md carried the literal
#     two-character sequence `\'` (`doesn\'t`) — quoting residue from a
#     shell-escaped write. CommonMark happens to swallow it in a rendered
#     page, which is why nobody saw it; the consumer that reads these files
#     raw is every assistant, and for it the file says `doesn\'t`.
#
# The gate already watched the Lean, the README census, the forecast table and
# ci.yml, and never once read the guide. These legs close that last prose
# surface, and they read CLAUDE.md's own two stated rules as contracts: the
# invariant sentence ("zero sorry, zero user-defined axioms, kernel-clean under
# [propext, Classical.choice, Quot.sound]") and "Do not copy theorem, sorry,
# axiom, build, or commit counts into this repository" — the latter measured
# CLEAN of any count-shaped claim at aeeca347, so the leg costs nothing today
# and stops the exact drift the prose forbids.
#
# Scope, stated so it is not mistaken for more than it is: the command, debris
# and count legs run over every prose doc; the module-inventory leg runs over
# CLAUDE.md alone (the README's theorem receipts are already resolved by
# `readme_violations` against the compiled census). The legs are
# ONE-DIRECTIONAL on purpose: a guide may name a subset of the corpus — it
# lists the spine, not all 29 modules — but nothing it names as a fact may be
# absent from the repo. A guide pointing at a target, a rule, a module or a
# command that does not exist is worse than no guide.

#: The assistant-facing manual. Its name is also the gate's own citation
#: target ("CLAUDE.md hard rule 2"), which the rule-citation leg keeps honest.
GUIDE_REL = "CLAUDE.md"

#: Markdown a consumer reads as claims: the guide, the human page, the source
#: list, and the published forecast receipts.
DOC_RELS = (GUIDE_REL, "README.md", "REFERENCES.md", FORECAST_REL)

#: Commands the guide authorises, and the file that says whether they exist.
#: A fenced block or an inline code span is a command; a sentence is prose.
#: Splitting them this way is what keeps "does this change make the math
#: clearer" out of the Makefile and `sorry: 0` out of the count leg.
_MD_FENCE_OPEN_RE = re.compile(r"^[ ]{0,3}(`{3,}|~{3,})(.*)$")
_MD_FENCE_CLOSE_RE = re.compile(r"^[ ]{0,3}(`{3,}|~{3,})[ \t]*$")
_MD_INLINE_CODE_RE = re.compile(r"`([^`\n]*)`")
_LAKE_BUILD_RE = re.compile(r"\blake\s+build\s+(\S+)")
_MAKE_RE = re.compile(r"(?<![A-Za-z0-9_])make\s+([A-Za-z][A-Za-z0-9_.-]*)")
_BARE_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")

#: `\'` and `\"` BETWEEN WORD CHARACTERS: CommonMark swallows these, so a
#: renderer never showed the residue and only a raw reader (an assistant)
#: inherits it. Two guards keep a real escape out of the finding: the
#: letter-on-both-sides anchor, and the line must carry no bare quote once the
#: escaped ones are removed — `echo 'it\'s'` has a live quoting context, while
#: `doesn\'t` has nothing but the residue. Because a fenced listing is read raw
#: too, this leg scans whole lines rather than the prose surface.
_MD_ESCAPE_DEBRIS_RE = re.compile(r"(?<=[A-Za-z])\\['\"](?=[A-Za-z])")

#: A hand-typed count: a number on either side of a census noun. The census
#: block this rule forbids lives inside a fenced block, so the prose-only
#: surface already exempts the machine-generated copy.
_MD_COUNT_RE = re.compile(
    r"\b\d[\d,]*\s+(theorems?|lemmas?|declarations?|modules?|files|axioms?|"
    r"sorries|commits|builds?)\b"
    r"|\b(theorems?|lemmas?|declarations?|modules?|files|axioms?|sorry|"
    r"axiom|commits?|build)\s*[:=]\s*\d",
    re.I,
)

#: Shapes of the guide's module inventory: a spine table's first cell, and a
#: failure-mode bullet's label.
_SPINE_ROW_RE = re.compile(r"^\s*\|\s*`([A-Za-z_][A-Za-z0-9_]*)`\s*\|")
_SPINE_BULLET_RE = re.compile(r"^\s*[-*]\s*`([A-Za-z_][A-Za-z0-9_]*)`\s*[—–-]")
_SPINE_DECL_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_.']*$")
_HARD_RULE_HEADING_RE = re.compile(r"^#{1,6}\s.*hard rule", re.I)
_HARD_RULE_ITEM_RE = re.compile(r"^\s*(\d+)\.\s")
_HEADING_RE = re.compile(r"^#{1,6}\s")
_GATE_RULE_CITE_RE = re.compile(r"hard rule\s+(\d+)")


def read_text(path):
    with open(path, "r", encoding="utf-8") as fh:
        return fh.read()


def split_markdown(text):
    """(prose_lines, command_lines) as lists of `(line_no, line)`.

    Fenced blocks and inline code spans are commands: they are what a reader
    copies. Everything else is prose: what a reader believes. Follows
    CommonMark fence matching (same fence character, closing length >= opening
    length, no info string on closing fences) so nested/mismatched fences
    cannot misclassify prose as code or vice versa.
    """
    prose, cmds = [], []
    fence_char = None
    fence_len = 0
    for no, line in enumerate(text.splitlines(), start=1):
        if fence_char is None:
            m_open = _MD_FENCE_OPEN_RE.match(line)
            if m_open and not (m_open.group(1)[0] == "`" and "`" in m_open.group(2)):
                fence_char = m_open.group(1)[0]
                fence_len = len(m_open.group(1))
                cmds.append((no, line))
                continue
        else:
            m_close = _MD_FENCE_CLOSE_RE.match(line)
            if m_close and m_close.group(1)[0] == fence_char and len(m_close.group(1)) >= fence_len:
                fence_char = None
                fence_len = 0
                cmds.append((no, line))
                continue
            cmds.append((no, line))
            continue
        for span in _MD_INLINE_CODE_RE.finditer(line):
            cmds.append((no, span.group(1)))
        prose.append((no, line))
    return prose, cmds


def strip_inline_code(line):
    """A prose line with its commands removed, for legs that read sentences."""
    return _MD_INLINE_CODE_RE.sub(" ", line)


def _lake_targets_from_text_regex(text):
    """Fallback TOML target extractor when `tomllib` is unavailable."""
    names = set()
    section = None
    in_defaults = False
    for raw_line in text.splitlines():
        line = re.sub(r"#.*$", "", raw_line).strip()
        if not line:
            continue
        if in_defaults:
            names.update(re.findall(r"""["']([^"']+)["']""", line))
            if "]" in line:
                in_defaults = False
            continue
        m = re.match(r"^\[\[([A-Za-z_]+)\]\]$", line)
        if m:
            section = m.group(1)
            continue
        if re.match(r"^\[[^\]]+\]$", line):
            section = None
            continue
        m = re.match(r"""^name\s*=\s*["']([^"']+)["']$""", line)
        if m and section in ("lean_lib", "lean_exe"):
            names.add(m.group(1))
        m = re.match(r"^defaultTargets\s*=\s*\[(.*)$", line)
        if m:
            rest = m.group(1)
            names.update(re.findall(r"""["']([^"']+)["']""", rest))
            if "]" not in rest:
                in_defaults = True
    return names


def lake_targets(root):
    """Target names `lakefile.toml` declares, as a set.

    Returns `(None, reason)` when there is no parsed authority to check a
    build command against: a leg that cannot resolve a name says so instead of
    certifying it. Uses stdlib `tomllib` (Python 3.11+) when available and
    falls back to a comment-/multiline-aware regex parser otherwise.
    """
    path = os.path.join(root, "lakefile.toml")
    if not os.path.isfile(path):
        if os.path.isfile(os.path.join(root, "lakefile.lean")):
            return None, "lakefile.lean (the DSL form) is not parsed by this leg"
        return None, "no lakefile.toml at %s" % root
    text = read_text(path)
    if tomllib is not None:
        try:
            data = tomllib.loads(text)
        except tomllib.TOMLDecodeError as exc:
            return None, "lakefile.toml is invalid TOML: %s" % exc
        names = set()
        defaults = data.get("defaultTargets")
        if isinstance(defaults, list):
            names.update(x for x in defaults if isinstance(x, str) and x)
        for key in ("lean_lib", "lean_exe"):
            entries = data.get(key)
            if isinstance(entries, list):
                for entry in entries:
                    if isinstance(entry, dict) and isinstance(entry.get("name"), str) and entry["name"]:
                        names.add(entry["name"])
        return names, ""
    return _lake_targets_from_text_regex(text), ""


def make_targets(root):
    """Rule names the `Makefile` can build, including `.PHONY` and multi-target rules."""
    path = os.path.join(root, "Makefile")
    if not os.path.isfile(path):
        return None
    names = set()
    for raw_line in read_text(path).splitlines():
        if raw_line.startswith("\t"):
            continue
        line = raw_line.split("#", 1)[0].strip()
        if not line:
            continue
        m = re.match(r"^\.PHONY\s*:(.*)$", line)
        if m:
            names.update(w for w in m.group(1).split() if w)
            continue
        m = re.match(r"^([A-Za-z0-9_.\- \t]+?)\s*:(?!=)", line)
        if m:
            lhs = m.group(1).strip()
            if "=" in lhs:
                continue
            for tok in lhs.split():
                if re.match(r"^[A-Za-z_][A-Za-z0-9_.-]*$", tok):
                    names.add(tok)
    return names


def guide_hard_rules(lines):
    """The numbers of the guide's numbered hard-rule list, in order.

    The list lives under the heading that names it and ends at the next
    heading, so a `1.` in some unrelated numbered prose cannot stand in for a
    rule the gate cites.
    """
    numbers, inside = [], False
    for _, line in lines:
        if _HARD_RULE_HEADING_RE.match(line):
            inside = True
            continue
        if inside and _HEADING_RE.match(line):
            break
        if inside:
            m = _HARD_RULE_ITEM_RE.match(line)
            if m:
                numbers.append(int(m.group(1)))
    return numbers


def guide_violations(root, docs=None, gate_source=None):
    """Every claim the prose docs make that the repository does not honor.

    `docs` maps a relative path to its text and `gate_source` is the audit
    script's own text; both default to what is on disk, and a test may pass
    them so one leg can be exercised without rebuilding a whole fixture.
    """
    v = []
    if docs is None:
        docs = {}
        for rel in DOC_RELS:
            path = os.path.join(root, rel)
            if os.path.isfile(path):
                docs[rel] = read_text(path)
    guide_rel = GUIDE_REL
    if guide_rel not in docs:
        return ["%s is missing — nothing tells an assistant the invariant, and "
                "the gate's own violation messages cite it by rule number" % guide_rel]

    guide_prose, _guide_cmds = split_markdown(docs[guide_rel])

    # 1. The invariant the whole corpus rests on must still be stated.
    raw = docs[guide_rel]
    for token in ("sorry", "axiom"):
        if token not in raw:
            v.append("%s no longer states the invariant: the word %r is gone, so "
                     "the sentence the gate enforces has no carrier" % (guide_rel, token))
    missing_axioms = [ax for ax in ALLOWED_AXIOMS if ax not in raw]
    if missing_axioms:
        v.append("%s no longer states the invariant: allowed axiom(s) %s missing, so "
                 "the sentence the gate enforces has no carrier"
                 % (guide_rel, ", ".join(repr(a) for a in missing_axioms)))

    # 2. `make <target>` / `lake build <target>` are only as good as the file
    #    that declares them. A bare name is checked case-exactly: Lake target
    #    names are case-sensitive, which is how `economy` escaped for a month.
    declared, why = lake_targets(root)
    rules = make_targets(root)
    for rel, text in sorted(docs.items()):
        _prose, cmds = split_markdown(text)
        for no, line in cmds:
            for m in _LAKE_BUILD_RE.finditer(line):
                tok = m.group(1).strip("\\")
                if not _BARE_NAME_RE.match(tok):
                    continue  # a path, a `+Module`, an `@pkg/x` or a flag: not a target name
                if declared is None:
                    v.append("%s:%d: `%s` names a Lake target but the authority is "
                             "unreadable: %s" % (rel, no, m.group(0).strip(), why))
                elif tok not in declared:
                    near = [n for n in sorted(declared) if n.lower() == tok.lower()]
                    v.append(
                        "%s:%d: `%s` is not a target lakefile.toml declares (%s). "
                        "Lake resolves a bare name as a target and `@%s` as a package, "
                        "and target names are case-sensitive%s — the corpus builds "
                        "with `%s`."
                        % (rel, no, m.group(0).strip(), ", ".join(sorted(declared)) or "(none)",
                           tok,
                           "; `%s` differs from `%s` by case alone" % (tok, near[0]) if near else "",
                           "lake build %s" % (near[0] if near else sorted(declared)[0] if declared else "<lib>")))
            for m in _MAKE_RE.finditer(line):
                tok = m.group(1)
                if rules is None:
                    v.append("%s:%d: `make %s` names a rule but there is no Makefile at "
                             "%s to declare it" % (rel, no, tok, root))
                elif tok not in rules:
                    v.append("%s:%d: `make %s` is not a rule the Makefile defines (%s)"
                             % (rel, no, tok, ", ".join(sorted(rules))))

    # 3. The spine the guide lists must be files that exist, and every
    #    backticked Lean identifier cited on a spine row or failure-mode
    #    bullet must resolve to a public declaration in that module.
    module_decls_cache = {}
    for no, line in guide_prose:
        for rx in (_SPINE_ROW_RE, _SPINE_BULLET_RE):
            m = rx.match(line)
            if not m:
                continue
            name = m.group(1)
            mod_rel = os.path.join("Economy", name + ".lean")
            mod_path = os.path.join(root, mod_rel)
            if not os.path.isfile(mod_path):
                v.append("%s:%d: the guide lists module `%s` but `Economy/%s.lean` "
                         "does not exist — a reader sent to edit it edits nothing"
                         % (guide_rel, no, name, name))
                break
            decls = module_decls_cache.get(name)
            if decls is None:
                scan, _code = scan_source(mod_rel, read_text(mod_path))
                decls = set()
                for d in scan.decls:
                    if not d.private:
                        decls.update(_decl_name_variants(d))
                module_decls_cache[name] = decls
            rest = line[m.end():]
            for span in _MD_INLINE_CODE_RE.finditer(rest):
                ident = span.group(1).strip()
                if not _SPINE_DECL_RE.match(ident):
                    continue
                if ident not in decls:
                    v.append("%s:%d: the guide cites `%s` under module `%s`, but "
                             "`Economy/%s.lean` declares no such public name"
                             % (guide_rel, no, ident, name, name))
            break

    # 4. The gate cites rules by number; the guide must still have them.
    if gate_source is None:
        gate = os.path.join(root, "scripts", "audit_axioms.py")
        gate_source = read_text(gate) if os.path.isfile(gate) else ""
    cited = sorted({int(n) for n in _GATE_RULE_CITE_RE.findall(gate_source)})
    have = guide_hard_rules(guide_prose)
    for n in cited:
        if n not in have:
            v.append("%s: the gate cites `CLAUDE.md hard rule %d` in a violation "
                     "message, but the guide's numbered rule list is %s — a reader "
                     "following a red build to the rule that bans it finds nothing"
                     % (guide_rel, n, ", ".join(str(x) for x in have) or "absent"))

    # 5-6. Document hygiene over every prose doc: escaped residue, which a raw
    #      reader sees anywhere including inside a listing, and hand-typed
    #      counts, which are a claim only in prose — the generated census block
    #      is a fence, and it is the one copy of the numbers this repository
    #      sanctions.
    for rel, text in sorted(docs.items()):
        for no, line in enumerate(text.splitlines(), start=1):
            unescaped = line.replace("\\'", "").replace('\\"', "")
            for m in _MD_ESCAPE_DEBRIS_RE.finditer(line):
                if m.group(0)[1] in unescaped:
                    # A bare quote survives on this line, so the backslash is
                    # doing real quoting work (`echo 'it\'s'`, a Lisp string),
                    # not leaving residue behind.
                    continue
                v.append("%s:%d: %r is quoting residue, not markdown — CommonMark "
                         "eats the backslash but every assistant reads this file raw "
                         "and sees it" % (rel, no, m.group(0)))
        prose, _ = split_markdown(text)
        for no, line in prose:
            m = _MD_COUNT_RE.search(strip_inline_code(line))
            if m:
                v.append("%s:%d: `%s` is a hand-typed count. %s forbids copying "
                         "theorem/sorry/axiom/build counts into the repository: the "
                         "generated census block in README.md (or `make census`) is "
                         "the only sanctioned copy, because only it moves with the "
                         "corpus" % (rel, no, m.group(0).strip(), guide_rel))
    return v


# --------------------------------------------------------------------------
# Kernel verification
# --------------------------------------------------------------------------

AXIOMS_SUFFIX = " depends on axioms:"
NOAX_SUFFIX = " does not depend on any axioms"


def build_probe_source(names, import_line="import Economy"):
    return "%s\n" % import_line + "".join("#print axioms %s\n" % nm for nm in names)


def _norm_name(s):
    """Kernel-printed declaration name -> the name we asked about.

    Lean 4.35 wraps the declaration name in a single pair of quotes
    (`'Economy.foo' depends on axioms: [...]`); older revisions print it bare.
    Strip at most one enclosing pair so primed Lean names (`Economy.foo'`,
    `'Economy.foo''`) retain their trailing apostrophes.
    """
    s = s.strip()
    if len(s) >= 2 and s[0] == "'" and s[-1] == "'":
        s = s[1:-1]
    return s.strip()


def parse_probe_output(output):
    """Split compiler output into (found profiles, unknown names, error lines)."""
    found = {}
    unknown = []
    errors = []
    lines = output.splitlines()
    i = 0
    while i < len(lines):
        raw = lines[i]
        s = raw.strip()
        i += 1
        if AXIOMS_SUFFIX in s:
            name, rest = s.split(AXIOMS_SUFFIX, 1)
            buf = rest.strip()
            # Lean 4's pretty-printer wraps long `#print axioms` lines across
            # indented continuation lines (e.g. `[propext,\n Classical.choice,\n Quot.sound]`,
            # or a line break before `[`). Join indented continuation lines up
            # to the closing `]`, while stopping before blank lines, errors, or
            # the next declaration's output so genuine truncation still fails closed.
            if (not buf or (buf.startswith("[") and "]" not in buf)):
                while i < len(lines) and "]" not in buf:
                    nxt_raw = lines[i]
                    nxt = nxt_raw.strip()
                    if not nxt or not nxt_raw[:1].isspace():
                        break
                    if (AXIOMS_SUFFIX in nxt or nxt.endswith(NOAX_SUFFIX)
                            or "error" in nxt.lower()
                            or re.search(r"unknown (?:identifier|constant) '(.+)'", nxt)):
                        break
                    if not buf and not nxt.startswith("["):
                        break
                    buf = (buf + " " + nxt).strip() if buf else nxt
                    i += 1
            # A truncated or malformed axiom list must never read as "no
            # axioms": only a complete `[...]` bracket pair with well-formed
            # comma-separated axiom identifiers is an answer.
            m = re.fullmatch(r"\[([^\[\]]*)\]", buf)
            if m is None:
                errors.append(s)
                continue
            inner = m.group(1).strip()
            if not inner:
                found[_norm_name(name)] = []
                continue
            parts = [a.strip() for a in inner.split(",")]
            if any((not a) or any(ch.isspace() for ch in a) for a in parts):
                errors.append(s)
                continue
            found[_norm_name(name)] = parts
        elif s.endswith(NOAX_SUFFIX):
            found[_norm_name(s[: -len(NOAX_SUFFIX)])] = []
            continue
        else:
            # `.+` (not `[^']+`): a primed name carries its own trailing
            # apostrophe (`'Economy.missing''`), and the closing quote is the
            # last one on the line; backtracking keeps trailing prose out.
            m = re.search(r"unknown (?:identifier|constant) '(.+)'", s)
            if m:
                unknown.append(m.group(1))
            elif "error" in s.lower():
                errors.append(s)
    return found, unknown, errors


def chunked(seq, size):
    size = max(1, size)
    for i in range(0, len(seq), size):
        yield seq[i:i + size]


class SlotRefused(RuntimeError):
    """The host build slot said no, or could not be consulted.

    Running the probe anyway would be the unfair option: an unleased
    `lake env lean` fans out per-core `lean` children that no gated caller can
    preempt, and the gated `lake build` owners get rc=76 instead of a CPU.
    """


def _clean_subprocess_env():
    """Strip GIT_* overrides so child lake/slot processes never read outer git state."""
    return {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}


def _atomic_write_text(path, content, *, refuse_symlink=True):
    """Write UTF-8 text atomically without following a symlink at `path`."""
    if not isinstance(path, str) or not path.strip() or "\x00" in path:
        raise ValueError("invalid output path: %r" % (path,))
    abs_path = os.path.abspath(path)
    if refuse_symlink and os.path.islink(abs_path):
        raise OSError("refusing to write through symlink: %s" % abs_path)
    if os.path.isdir(abs_path):
        raise OSError("refusing to write to directory: %s" % abs_path)
    parent = os.path.dirname(abs_path)
    if parent:
        os.makedirs(parent, exist_ok=True)
    fd, tmp_path = tempfile.mkstemp(
        prefix=".audit-axioms-", suffix=".tmp", dir=parent or "."
    )
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as fh:
            fh.write(content)
            fh.flush()
            os.fsync(fh.fileno())
        if refuse_symlink and os.path.islink(abs_path):
            raise OSError("refusing to write through symlink: %s" % abs_path)
        os.replace(tmp_path, abs_path)
    except BaseException:
        try:
            os.unlink(tmp_path)
        except OSError:
            pass
        raise


class BuildSlot:
    """A lease on `lean-build-slot.py`, taken per probe batch.

    `lake` only consults the slot table for `lake build`; `lake env lean`
    bypasses it entirely. So the kernel pass asks for a slot before each batch
    and releases it on the way out, which lets other lanes' builds interleave
    between our batches instead of queueing behind the whole audit.

    Three honest fallbacks, each announced in the log: the slot script is not
    on this host (a clean runner), the estate already holds one for us
    (`KAGAMI_LEAN_BUILD_SLOT_HELD` — taking a second would deadlock our own
    tree), or `--no-slot` was passed. In all three the batch is still bounded
    by its own wall clock, so an unleased probe can never run indefinitely.
    """

    def __init__(self, root, wait=None, log=None, script=None, locks_dir=None,
                 pid=None, enabled=True):
        self.root = root
        raw_wait = SLOT_WAIT if wait is None else wait
        if isinstance(raw_wait, bool) or not isinstance(raw_wait, int) or raw_wait < 0:
            raise SlotRefused("slot_wait must be an integer >= 0, got %r" % (wait,))
        self.wait = raw_wait
        self.log = log or (lambda msg: None)
        self.script = script or SLOT_SCRIPT
        self.locks_dir = locks_dir or os.environ.get(LOCKS_DIR_ENV) or DEFAULT_LOCKS_DIR
        self.pid = os.getpid() if pid is None else int(pid)
        # An explicit `script` means the caller knows what it is asking for
        # (the unit suite points at a fake adapter). The estate switch and
        # --no-slot turn off the default adapter, which is the one that would
        # otherwise queue real builds behind a test.
        self.enabled = enabled and not (
            script is None and os.environ.get("ECONOMY_AUDIT_NO_SLOT"))
        self.held = False
        self.note = None

    def __enter__(self):
        self.acquire()
        return self

    def __exit__(self, *exc_info):
        self.release()
        return False

    def acquire(self):
        if not self.enabled:
            self.note = "no slot lease (--no-slot): batch bounded by its wall clock"
            self.log("  " + self.note)
            return
        if os.environ.get(SLOT_HELD_ENV):
            self.note = "slot already held by our parent (%s): pass-through" % SLOT_HELD_ENV
            self.log("  " + self.note)
            return
        if not os.path.isfile(self.script):
            self.note = "no %s here: batch bounded by its wall clock" % self.script
            self.log("  " + self.note)
            return
        cmd = [sys.executable, self.script, "acquire", "--dir", self.locks_dir,
               "--project", self.root, "--wait", str(self.wait), "--pid", str(self.pid)]
        try:
            proc = subprocess.run(cmd, capture_output=True, text=True,
                                  timeout=self.wait + 120,
                                  env=_clean_subprocess_env())
        except (OSError, subprocess.TimeoutExpired) as exc:
            raise SlotRefused("cannot run %s: %s" % (self.script, exc))
        out = (proc.stdout or "").strip().splitlines()
        line = out[-1] if out else (proc.stderr or "").strip()[:200]
        if proc.returncode == 75:
            raise SlotRefused("host build slot refused us after %ds (%s)"
                              % (self.wait, line))
        if proc.returncode != 0:
            raise SlotRefused("host build slot could not be consulted (rc=%d: %s)"
                              % (proc.returncode, line))
        self.held = "slot=-1" not in line  # -1 means the slot leg is disabled
        self.note = "build slot %s" % line
        self.log("  " + self.note)

    def release(self):
        if not self.held:
            return
        self.held = False
        cmd = [sys.executable, self.script, "release", "--dir", self.locks_dir,
               "--pid", str(self.pid)]
        try:
            subprocess.run(cmd, capture_output=True, text=True, timeout=60,
                           env=_clean_subprocess_env())
        except (OSError, subprocess.TimeoutExpired):
            # The lease is reclaimable by proof-of-death, so this is pressure,
            # not a leak: the next acquirer sees our pid gone and takes it.
            self.log("  build slot release unconfirmed; the next acquirer reclaims it")


def _timeout_wrapper():
    """`timeout(1)` if it exists, else None (subprocess then bounds the run)."""
    for name in ("timeout", "gtimeout"):
        path = shutil.which(name)
        if path:
            return [path]
    return []


def run_kernel_audit(root, names, batch=80, timeout=None, log=None, lake=None,
                     tmpdir=None, extra_opts=None, slot_wait=None, use_slot=True,
                     slot_script=None, status=None):
    """Ask the kernel for every axiom profile. Returns (found, unknown, errors, notes).

    Batches are separate compiler runs: a Lean parse error stops the compiler
    reporting the rest of a file, so one bad probe line must not be able to
    silence 260 answers.

    Each batch runs under `timeout(1)` and, on this estate, under a
    `lean-build-slot.py` lease taken per batch and released between batches:
    `lake env lean` is invisible to the slot cap, and an unleased probe
    competes with every admitted `lake build` on the host.

    A batch that reaches its wall bound is not evidence about the corpus. It is
    halved and retried, down to WALL_SPLIT_FLOOR, because the honest reading of
    a slow batch on a busy host is "these declarations were not asked yet", not
    "these theorems are unsound". Whatever is left unanswered when splitting is
    exhausted is reported through `status` — `status["lost"]` (declarations the
    kernel never answered), `status["walls"]` (one line per wall) and
    `status["splits"]` (how often the host was too slow) — and the caller turns
    that into EX_TEMPFAIL, a retry, rather than a soundness red.
    """
    log = log or (lambda msg: None)
    if status is None:
        status = {}
    status.setdefault("lost", [])
    status.setdefault("walls", [])
    status.setdefault("splits", 0)
    if isinstance(batch, bool) or not isinstance(batch, int) or batch < 1:
        raise RuntimeError("batch must be an integer >= 1, got %r" % (batch,))
    if timeout is not None and (
        isinstance(timeout, bool) or not isinstance(timeout, int) or timeout < 1
    ):
        raise RuntimeError("timeout must be an integer >= 1s, got %r" % (timeout,))
    if slot_wait is not None and (
        isinstance(slot_wait, bool) or not isinstance(slot_wait, int) or slot_wait < 0
    ):
        raise RuntimeError("slot_wait must be an integer >= 0s, got %r" % (slot_wait,))
    lake = lake or shutil.which("lake")
    if not lake:
        raise RuntimeError("lake not on PATH")
    if not os.path.isfile(lake):
        raise RuntimeError("lake %s does not exist" % lake)
    opts = list(extra_opts if extra_opts is not None else ["-D", "autoImplicit=false"])
    wrapper = _timeout_wrapper()
    found = {}
    unknown = []
    errors = []
    notes = []
    own_tmp = tmpdir is None
    tmpdir = tmpdir or tempfile.mkdtemp(prefix="economy-axiom-audit-")
    try:
        queue = [[list(chunk), 0] for chunk in chunked(names, batch)]
        seq = 0
        while queue:
            chunk, depth = queue.pop(0)
            seq += 1
            probe = os.path.join(tmpdir, "AxiomProbe%d.lean" % seq)
            with open(probe, "w", encoding="utf-8") as fh:
                fh.write(build_probe_source(chunk))
            lease = BuildSlot(root, wait=slot_wait, log=log, enabled=use_slot,
                              script=slot_script)
            walled = None
            with lease:
                bound = timeout if timeout is not None else (
                    PROBE_LEASED_S if lease.held else PROBE_UNLEASED_S)
                argv = (list(wrapper) + [str(bound)] if wrapper else []) + \
                    [lake, "-d", root, "env", "lean"] + opts + [probe]
                log("  probe batch #%d (%d declarations, <=%ds%s%s)"
                    % (seq, len(chunk), bound,
                       ", slot held" if lease.held else "",
                       ", split depth %d" % depth if depth else ""))
                try:
                    proc = subprocess.run(argv, cwd=root, capture_output=True,
                                          text=True, timeout=bound + 60,
                                          env=_clean_subprocess_env())
                except subprocess.TimeoutExpired:
                    walled = "probe batch #%d timed out in the harness after %ds" \
                             % (seq, bound + 60)
                    tail = ""
                except OSError as exc:
                    raise RuntimeError("cannot run %s: %s" % (argv[0], exc))
                else:
                    if proc.returncode in (124, 137, 143) or proc.returncode < 0:
                        walled = "probe batch #%d hit its %ds wall bound (rc=%d)" \
                                 % (seq, bound, proc.returncode)
                        tail = (proc.stdout + proc.stderr).strip()[:200]
                if walled is None:
                    out, unk, errs = parse_probe_output(
                        proc.stdout + "\n" + proc.stderr)
                    found.update(out)
                    unknown.extend(unk)
                    errors.extend(errs)
                    if not out and not unk:
                        notes.append(
                            "probe batch #%d produced no axiom profile (rc=%d): %s"
                            % (seq, proc.returncode,
                               (proc.stdout + proc.stderr).strip()[:200]))
                    elif proc.returncode != 0 and not unk and not errs:
                        notes.append(
                            "probe batch #%d exited rc=%d despite printing axiom lines: %s"
                            % (seq, proc.returncode,
                               (proc.stdout + proc.stderr).strip()[:200]))
            if walled is not None:
                status["walls"].append("%s: %s" % (walled, tail) if tail else walled)
                if len(chunk) > WALL_SPLIT_FLOOR and depth < WALL_SPLIT_DEPTH:
                    mid = len(chunk) // 2
                    queue[:0] = [[chunk[:mid], depth + 1], [chunk[mid:], depth + 1]]
                    status["splits"] += 1
                    log("  %s — %d declarations split into %d+%d and retried"
                        % (walled, len(chunk), mid, len(chunk) - mid))
                    continue
                status["lost"].extend(chunk)
                errors.append("%s%s, and %d declaration(s) remain unverified: %s"
                              % (WALL_TAG, walled, len(chunk),
                                 ", ".join(chunk[:8])))
    finally:
        if own_tmp:
            shutil.rmtree(tmpdir, ignore_errors=True)
    return found, unknown, errors, notes


def kernel_violations(c, found, unknown, errors, notes, lost=()):
    """Soundness verdicts from a kernel pass.

    `lost` is the set of declarations the compiler never answered because its
    batches hit the wall bound. They are NOT violations: `#print axioms` was
    never asked, so there is no evidence either way, and listing them as
    violations would let a busy host demote the corpus with 80 fabricated
    soundness findings. They surface as EX_TEMPFAIL instead, by way of the
    caller, and the gate stays unable to say CLEAN.
    """
    v = []
    allowed = set(ALLOWED_AXIOMS)
    silent = set(lost)
    expected = [d.full for d in c["public_kernel"]]
    for nm in sorted(set(unknown)):
        v.append("kernel: `%s` is not a live declaration (the census is stale)" % nm)
    for nm in expected:
        if nm not in found and nm not in silent:
            v.append("kernel: no `#print axioms` answer for `%s`" % nm)
    for nm in sorted(set(found) - set(expected)):
        v.append("kernel: answered for `%s`, which the static census does not list" % nm)
    for nm in sorted(found):
        for ax in found[nm]:
            if ax not in allowed:
                v.append("kernel: `%s` depends on `%s`, outside the allowed [%s]"
                         % (nm, ax, ", ".join(ALLOWED_AXIOMS)))
    for nt in notes:
        v.append("kernel: %s" % nt)
    for e in [e for e in errors if not e.startswith(WALL_TAG)][:20]:
        v.append("kernel: %s" % e)
    return v


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------


def evaluate(root, verify_kernel=False, skip_readme=False, skip_ci=False,
             skip_guide=False,
             batch=80, timeout=None, lake=None, log=None,
             slot_wait=None, use_slot=True, slot_script=None):
    """Run the requested gates. Returns (exit_code, census, report).

    0 CLEAN, 1 violations, 2 the gate could not run, and EX_TEMPFAIL (75) when
    the kernel pass ran but a busy host kept it from asking every declaration:
    no verdict either way, so a retry is the only honest next step.
    """
    c = census(root)
    report = {"violations": [], "found": {}, "notes": [], "kernel": False, "rc": 0,
              "kernel_lost": [], "kernel_walls": [], "kernel_splits": 0}
    report["violations"].extend(static_violations(root, c))
    if not skip_readme:
        report["violations"].extend(readme_violations(root, c))
        report["violations"].extend(forecast_violations(root, c))
    if not skip_ci:
        report["violations"].extend(ci_violations(root))
    if not skip_guide:
        report["violations"].extend(guide_violations(root))
    if verify_kernel:
        status = {}
        try:
            found, unknown, errors, notes = run_kernel_audit(
                root, [d.full for d in c["public_kernel"]], batch=batch,
                timeout=timeout, log=log, lake=lake,
                slot_wait=slot_wait, use_slot=use_slot,
                slot_script=slot_script, status=status)
        except RuntimeError as exc:
            return 2, c, {"violations": ["gate cannot run: %s" % exc],
                          "found": {}, "notes": [], "kernel": False, "rc": 2,
                          "kernel_lost": [], "kernel_walls": [], "kernel_splits": 0}
        report["found"] = found
        report["errors"] = errors
        report["notes"] = notes
        report["kernel"] = True
        report["kernel_lost"] = list(status.get("lost") or [])
        report["kernel_walls"] = list(status.get("walls") or [])
        report["kernel_splits"] = int(status.get("splits") or 0)
        report["violations"].extend(kernel_violations(
            c, found, unknown, errors, notes, lost=report["kernel_lost"]))
    if report["violations"]:
        report["rc"] = 1
    elif report["kernel_lost"]:
        report["rc"] = EX_TEMPFAIL
    else:
        report["rc"] = 0
    return report["rc"], c, report


def emit_json(path, root, c, report):
    found = report["found"]
    payload = {
        "root": root,
        "counts": c["counts"],
        "allowed_axioms": list(ALLOWED_AXIOMS),
        "kernel_verified": bool(report["kernel"]),
        "kernel_declarations_checked": len(found),
        "axiom_profiles": {nm: found[nm] for nm in sorted(found)},
        "distinct_axioms_seen": sorted({ax for v in found.values() for ax in v}),
        "decide_tactic_mentions": len(c["detail"]["decide_lines"]),
        "in_source_print_axioms": c["detail"]["print_axioms_in_sources"],
        "public_kernel_decls": c["counts"]["public_kernel_decls"],
        "violations": report["violations"],
        "notes": report["notes"],
        # A wall bound is a host condition, not a verdict. `clean` means the
        # kernel answered for every declaration it was asked about AND nothing
        # was outside the allowed set; a pass that lost declarations is neither
        # clean nor dirty, it is incomplete, and `kernel_incomplete` says so.
        "kernel_incomplete": bool(report.get("kernel_lost")),
        "kernel_unverified_declarations": sorted(report.get("kernel_lost") or []),
        "kernel_wall_bound_events": list(report.get("kernel_walls") or []),
        "kernel_batches_split": int(report.get("kernel_splits") or 0),
        "clean": (not report["violations"]) and not report.get("kernel_lost"),
        "exit_code": report["rc"],
    }
    serialized = json.dumps(payload, indent=2, sort_keys=True, allow_nan=False) + "\n"
    _atomic_write_text(path, serialized, refuse_symlink=True)


def print_census_block(root):
    """Render the census block for this corpus, with README's citations counted."""
    c = census(root)
    path = os.path.join(root, "README.md")
    text = ""
    if os.path.isfile(path):
        with open(path, "r", encoding="utf-8") as fh:
            text = fh.read()
    exp = readme_expected(c, readme_citations(text))
    lines = ["# %s" % CENSUS_BEGIN]
    lines += ["%s: %s" % (k, exp[k]) for k in CENSUS_KEYS]
    lines.append("# %s" % CENSUS_END)
    return "\n".join(lines)


def write_census_block(root):
    """Refresh the census block in README.md in place.

    This is what makes the numbers derived rather than copied: nothing in the
    repository is hand-typed, and --check fails if the block disagrees with the
    corpus, so a stale claim is a red build instead of a quiet lie.
    """
    path = os.path.join(root, "README.md")
    if os.path.islink(path):
        raise SystemExit("README.md in %s is a symlink — refusing to write through it" % root)
    if not os.path.isfile(path):
        raise SystemExit("README.md not found in %s — refusing to invent its structure" % root)
    with open(path, "r", encoding="utf-8") as fh:
        text = fh.read()
    status, reason, span = _locate_census_block(text)
    if status == "absent":
        raise SystemExit(
            "README.md carries no `%s` marker; add the census section first, then refresh"
            % CENSUS_BEGIN)
    if status != "ok":
        raise SystemExit("README.md carries a malformed `%s` census block: %s"
                         % (CENSUS_BEGIN, reason))
    block = print_census_block(root)
    lo, hi = span
    new_text = text[:lo] + block + text[hi:]
    _atomic_write_text(path, new_text, refuse_symlink=True)
    return block


def main(argv=None):
    ap = argparse.ArgumentParser(description="axiom/sorry gate for the economy corpus")
    ap.add_argument("--root", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))),
                    help="repository root (default: parent of scripts/)")
    ap.add_argument("--check", action="store_true", help="run the static gate (default)")
    ap.add_argument("--verify-kernel", dest="verify_kernel", action="store_true",
                    help="also query the kernel for every axiom profile")
    ap.add_argument("--json", dest="json_out", help="write a machine-readable report here")
    ap.add_argument("--batch", type=int, default=80, help="declarations per probe file")
    ap.add_argument("--timeout", type=int, default=None,
                    help="wall seconds per probe batch (default: %d with a build"
                         " slot held, %d if the slot lease is unavailable)"
                         % (PROBE_LEASED_S, PROBE_UNLEASED_S))
    ap.add_argument("--slot-wait", dest="slot_wait", type=int, default=None,
                    help="seconds to wait for a build slot (default %d)" % SLOT_WAIT)
    ap.add_argument("--no-slot", dest="use_slot", action="store_false",
                    help="skip the lean-build slot lease (hosts outside the estate)")
    ap.add_argument("--lake", default=None, help="lake executable")
    ap.add_argument("--skip-readme", dest="skip_readme", action="store_true")
    ap.add_argument("--skip-ci", dest="skip_ci", action="store_true")
    ap.add_argument("--skip-guide", dest="skip_guide", action="store_true",
                    help="skip the prose-doc contract (CLAUDE.md/README commands, "
                         "module inventory, escaped residue, hand-typed counts)")
    ap.add_argument("--quiet", action="store_true")
    ap.add_argument("--print-census", dest="print_census", action="store_true",
                    help="print the README census block for this corpus and exit")
    ap.add_argument("--write-census", dest="write_census", action="store_true",
                    help="refresh the census block in README.md in place and exit")
    args = ap.parse_args(argv)

    if not args.root or "\x00" in args.root:
        print("audit_axioms: invalid --root path", file=sys.stderr)
        return 2
    root = os.path.abspath(args.root)
    if not os.path.isdir(root):
        print("audit_axioms: --root is not a directory: %s" % root, file=sys.stderr)
        return 2
    if args.batch < 1:
        print("audit_axioms: --batch must be >= 1, got %d" % args.batch, file=sys.stderr)
        return 2
    if args.timeout is not None and args.timeout < 1:
        print("audit_axioms: --timeout must be >= 1s, got %d" % args.timeout, file=sys.stderr)
        return 2
    if args.slot_wait is not None and args.slot_wait < 0:
        print("audit_axioms: --slot-wait must be >= 0s, got %d" % args.slot_wait, file=sys.stderr)
        return 2
    if args.print_census:
        try:
            print(print_census_block(root))
        except OSError as exc:
            print("audit_axioms: cannot print census: %s" % exc, file=sys.stderr)
            return 2
        return 0
    if args.write_census:
        try:
            print(write_census_block(root))
        except OSError as exc:
            print("audit_axioms: cannot write census: %s" % exc, file=sys.stderr)
            return 2
        return 0

    log = (lambda msg: None) if args.quiet else print
    try:
        rc, c, report = evaluate(
            root, verify_kernel=args.verify_kernel, skip_readme=args.skip_readme,
            skip_ci=args.skip_ci, skip_guide=args.skip_guide,
            batch=args.batch, timeout=args.timeout,
            lake=args.lake, log=log, slot_wait=args.slot_wait, use_slot=args.use_slot)
    except (OSError, ValueError) as exc:
        print("audit_axioms: gate cannot run: %s" % exc, file=sys.stderr)
        return 2
    counts = c["counts"]
    if not args.quiet:
        log("economy axiom gate — %s" % root)
        log("  files=%(lean_files)d theorem=%(theorem_count)d lemma=%(lemma_count)d "
            "other=%(other_decl_count)d private=%(private_decls)d" % counts)
        log("  code bans: sorry=%(sorry_in_code)d native_decide=%(native_decide_in_code)d "
            "axiom=%(user_axioms)d placeholder=%(placeholders)d" % counts)
        log("  kernel-checkable public declarations: %(public_kernel_decls)d" % counts)
        if report["found"]:
            seen = sorted({ax for v in report["found"].values() for ax in v})
            log("  kernel verified %d declarations, axioms seen: %s"
                % (len(report["found"]), ", ".join(seen) or "(none)"))
    if args.json_out is not None:
        try:
            emit_json(args.json_out, root, c, report)
        except (OSError, ValueError) as exc:
            print("audit_axioms: cannot write --json %s: %s" % (args.json_out, exc),
                  file=sys.stderr)
            return 2
    if rc == 0:
        if args.verify_kernel:
            print("CLEAN: 0 sorry, 0 native_decide, 0 user axioms; kernel verified every "
                  "public theorem under [%s]" % ", ".join(ALLOWED_AXIOMS))
        else:
            print("CLEAN: 0 sorry, 0 native_decide, 0 user axioms; README census, "
                  "forecast-table citations, CI wiring and the prose-doc contract "
                  "pinned")
    elif rc == EX_TEMPFAIL:
        lost = report.get("kernel_lost") or []
        print("INCOMPLETE (exit %d): the static gate is clean but the kernel was never "
              "asked for %d of %d public declarations — their probe batches hit the wall "
              "bound even after splitting. This run carries NO soundness verdict: the "
              "corpus is neither certified nor indicted. Retry on a quieter host."
              % (EX_TEMPFAIL, len(lost), counts["public_kernel_decls"]))
        for w in (report.get("kernel_walls") or [])[:5]:
            print("  wall: %s" % w)
        for nm in sorted(lost)[:10]:
            print("  unverified: %s" % nm)
        if len(lost) > 10:
            print("  ... %d more unverified" % (len(lost) - 10))
    else:
        print("VIOLATIONS (%d):" % len(report["violations"]))
        for item in report["violations"]:
            print("  - %s" % item)
        lost = report.get("kernel_lost") or []
        if lost:
            print("  (and %d declaration(s) the kernel never answered — see the "
                  "wall lines above; they are unverified, not violations)" % len(lost))
    if report["notes"] and not args.verify_kernel:
        for nt in report["notes"]:
            print("  note: %s" % nt)
    return rc


if __name__ == "__main__":
    sys.exit(main())
