#!/usr/bin/env python3
"""Tests for scripts/audit_axioms.py — the economy soundness gate.

Everything here runs without Lean. The kernel path is exercised against a
`lake` shim that echoes canned `#print axioms` output, so the batching,
command construction and parsing are pinned even on a machine with no
toolchain. One test does touch the real corpus: the static claim (no sorry,
no native_decide, no user axioms, README census pinned) must hold at HEAD.
"""

import json
import os
import subprocess
import sys
import tempfile
import unittest

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)

import audit_axioms as A  # noqa: E402

REPO_ROOT = os.path.dirname(SCRIPT_DIR)

# The unit suite must never queue on the host's real slot table: it checks
# command construction, not admission. BuildSlotLease below exercises the
# lease itself against a fake adapter, which is an explicit `script=` and so
# is unaffected by this switch.
os.environ["ECONOMY_AUDIT_NO_SLOT"] = "1"


def write(path, text):
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, "w", encoding="utf-8") as fh:
        fh.write(text)
    return path


# --------------------------------------------------------------------------
# Stripping
# --------------------------------------------------------------------------


class StripComments(unittest.TestCase):

    def test_offsets_are_preserved(self):
        src = "theorem a : True := by\n  /- block -/\n  sorry -- trailing\n"
        out = A.strip_comments(src)
        self.assertEqual(len(out), len(src))
        self.assertEqual([i for i, ch in enumerate(out) if ch == "\n"],
                         [i for i, ch in enumerate(src) if ch == "\n"])

    def test_line_comment_is_blanked(self):
        out = A.strip_comments("theorem foo : T := by\n  exact bar -- sorry here\n")
        self.assertNotIn("sorry", out)

    def test_doc_comment_is_blanked(self):
        out = A.strip_comments("/-- This proves no sorry is used. -/\ntheorem foo : T\n")
        self.assertNotIn("sorry", out)

    def test_nested_block_comments(self):
        src = "/- outer /- inner sorry -/ still comment -/\ntheorem real : T := sorry\n"
        out = A.strip_comments(src)
        self.assertEqual(out.count("sorry"), 1)

    def test_sorry_inside_string_is_not_code(self):
        out = A.strip_comments('#eval "sorry"\ntheorem foo : T := sorry\n')
        self.assertEqual(out.count("sorry"), 1)

    def test_raw_string_with_hash_delimiters(self):
        out = A.strip_comments('def s := #"sorry inside"#\ntheorem foo : T := sorry\n')
        self.assertEqual(out.count("sorry"), 1)

    def test_apostrophe_in_line_comment_does_not_swallow_code(self):
        # `don't` inside a comment must not open a char literal that hides the
        # real sorry on the next line.
        src = "-- don't panic\ntheorem foo : T := sorry\n"
        out = A.strip_comments(src)
        self.assertIn("sorry", out)


class TokenBoundary(unittest.TestCase):

    def test_substring_is_not_a_hit(self):
        self.assertEqual(A.token_hits("lemma sorry_ax_used : True := trivial", "sorry"), [])
        self.assertEqual(A.token_hits("def sorryNot : Nat := 1", "sorry"), [])

    def test_native_decide_is_not_double_counted_as_decide(self):
        line = "by native_decide"
        self.assertEqual(len(A.token_hits(line, "native_decide")), 1)
        # the `_` before `decide` is an identifier character, so the bare
        # `decide` scan cannot report the tail of `native_decide`
        self.assertEqual(A.token_hits(line, "decide"), [])

    def test_bare_decide_and_sorryax_boundaries(self):
        self.assertEqual(len(A.token_hits("by decide", "decide")), 1)
        self.assertEqual(A.token_hits("Term sorryAx Nat", "sorry"), [])

    def test_universe_instantiated_sorryax_is_a_hit(self):
        # `sorryAx.{0}` is the same constant with a universe argument; the
        # trailing `.{` must not launder it past the token boundary.
        self.assertEqual(len(A.token_hits("x := sorryAx.{0}", "sorryAx")), 1)
        self.assertEqual(len(A.token_hits("x := _root_.sorryAx.{u_1}", "sorryAx")), 1)
        s = A.scan_source("Economy/Foo.lean", "theorem bad : Nat := sorryAx.{0}\n")[0]
        self.assertEqual(s.sorryax, [1])

    def test_sorryax_projection_is_not_a_hit(self):
        # A dotted projection off another identifier is a different name.
        self.assertEqual(A.token_hits("x := sorryAx.foo", "sorryAx"), [])


# --------------------------------------------------------------------------
# Declaration scanning
# --------------------------------------------------------------------------


class ScanSource(unittest.TestCase):

    def scan(self, src):
        return A.scan_source("Economy/Foo.lean", src)[0]

    def test_namespace_stack_builds_full_names(self):
        src = (
            "namespace Economy\n"
            "namespace SolowGrowth\n"
            "theorem ghost : True := trivial\n"
            "end SolowGrowth\n"
            "theorem outer : True := trivial\n"
            "end Economy\n"
        )
        decls = self.scan(src).decls
        self.assertEqual([d.full for d in decls],
                         ["Economy.SolowGrowth.ghost", "Economy.outer"])

    def test_binders_and_unicode_do_not_leak_into_names(self):
        src = "namespace Economy\ntheorem foo {α : Type} (h : 0 < (1:ℝ)) : T := by\n  linarith\nend Economy\n"
        decls = self.scan(src).decls
        self.assertEqual(decls[0].full, "Economy.foo")

    def test_protected_and_private_modifiers(self):
        src = ("private lemma hid : True := trivial\n"
               "protected theorem vis : True := trivial\n"
               "noncomputable def f : Nat := 1\n")
        decls = self.scan(src).decls
        self.assertEqual([d.private for d in decls], [True, False, False])
        self.assertEqual([d.kind for d in decls], ["lemma", "theorem", "def"])

    def test_instance_without_name_is_counted_not_named(self):
        decls = self.scan("instance : Coe Nat Int := ⟨Int.ofNat⟩\n").decls
        self.assertEqual(len(decls), 1)
        self.assertEqual(decls[0].full, "")

    def test_commented_out_theorem_is_not_in_the_census(self):
        decls = self.scan("-- theorem gone : True := trivial\n/- theorem also : T := sorry -/\n").decls
        self.assertEqual(decls, [])

    def test_sorry_in_code_is_found_with_line_number(self):
        s = self.scan("theorem a : T := by\n  sorry\n")
        self.assertEqual(s.sorry, [2])

    def test_sorry_only_in_docstring_is_not_found(self):
        s = self.scan("/-- formerly a sorry, now proved -/\ntheorem a : T := trivial\n")
        self.assertEqual(s.sorry, [])

    def test_universe_suffixed_declaration_names(self):
        # `foo.{u}` must be read as `foo`, not `foo.` — a trailing dot would
        # make the census disagree with the kernel's name for the decl.
        decls = self.scan("theorem foo.{u} : True := trivial\n").decls
        self.assertEqual([(d.name, d.full) for d in decls], [("foo", "foo")])

    def test_universe_suffixed_axiom_name(self):
        s = self.scan("axiom bad.{u} : True\n")
        self.assertEqual(s.axioms, [("bad", 1)])
        self.assertEqual(s.decls[0].full, "bad")

    def test_root_qualified_universe_suffixed_name(self):
        decls = self.scan("theorem _root_.foo.{u} : True := trivial\n").decls
        self.assertEqual([(d.name, d.full) for d in decls], [("foo", "foo")])

    def test_guillemet_declaration_names(self):
        # «...» names may contain spaces and colons; truncating at the first
        # space/colon invents a wrong name for the census.
        decls = self.scan("theorem «my theorem» : True := trivial\n").decls
        self.assertEqual([(d.name, d.full) for d in decls],
                         [("«my theorem»", "«my theorem»")])
        s = self.scan("axiom «a:b» : True\n")
        self.assertEqual(s.axioms, [("«a:b»", 1)])

    def test_mutual_block_does_not_pop_the_enclosing_namespace(self):
        src = (
            "namespace N\n"
            "mutual\n"
            "  def a : Nat := 1\n"
            "  def b : Nat := 2\n"
            "end\n"
            "def c : Nat := 3\n"
            "end N\n"
        )
        decls = self.scan(src).decls
        self.assertEqual([d.full for d in decls], ["N.a", "N.b", "N.c"])

    def test_end_mutual_closes_a_mutual_block(self):
        src = (
            "namespace N\n"
            "mutual\n"
            "  def a : Nat := 1\n"
            "end mutual\n"
            "def c : Nat := 3\n"
            "end N\n"
        )
        decls = self.scan(src).decls
        self.assertEqual([d.full for d in decls], ["N.a", "N.c"])

    def test_native_decide_and_bare_decide_are_separated(self):
        s = self.scan("theorem a : T := by native_decide\ntheorem b : T := by decide\n")
        self.assertEqual(s.native_decide, [1])
        self.assertEqual(s.decide, [2])

    def test_user_axiom_is_recorded(self):
        s = self.scan("axiom myAssumption : T\n")
        self.assertEqual(s.axioms, [("myAssumption", 1)])

    def test_axiom_word_in_prose_is_not_a_declaration(self):
        s = self.scan("/-- no axiom here -/\ntheorem a : T := trivial\n")
        self.assertEqual(s.axioms, [])

    def test_placeholder_body_on_theorem_is_flagged(self):
        s = self.scan("theorem a : P := True\ntheorem b : Q := by trivial\n")
        self.assertEqual(s.placeholders, [1])

    def test_placeholder_body_on_def_is_not_flagged(self):
        s = self.scan("def marker : Prop := True\n").decls
        self.assertEqual(s[0].kind, "def")
        self.assertEqual(self.scan("def marker : Prop := True\n").placeholders, [])

    def test_placeholder_body_on_the_next_line_is_still_flagged(self):
        s = self.scan("theorem a : P :=\n  trivial\n")
        self.assertEqual(s.placeholders, [2])

    def test_real_constructor_body_is_not_a_placeholder(self):
        s = self.scan("theorem a : True := True.intro\ntheorem b : T := by\n  exact foo\n")
        self.assertEqual(s.placeholders, [])

    def test_print_axioms_in_source_is_counted(self):
        s = self.scan("theorem a : T := trivial\n#print axioms a\n")
        self.assertEqual(s.print_axioms, 1)


# --------------------------------------------------------------------------
# Fixture repository
# --------------------------------------------------------------------------

CLEAN_MODULE = """namespace Economy
namespace Sub

/-- Cited by the README. -/
theorem headline_result (h : 0 < (1 : Nat)) : 0 < 1 := Nat.succ_pos 0

private lemma helper_thing : 1 < 2 := by decide

end Sub
end Economy
"""

OTHER_MODULE = """namespace Economy

theorem second_result : 0 = 0 := rfl

def calExample2026 : Nat := 3

end Economy
"""


def census_block(**over):
    vals = {
        "lean_files": 2,
        "theorem_count": 2,
        "lemma_count": 1,
        "other_decl_count": 1,
        "private_decls": 1,
        "public_kernel_decls": 2,
        "sorry_in_code": 0,
        "native_decide_in_code": 0,
        "user_axioms": 0,
        "placeholders": 0,
        "theorem_citations": 2,
        "allowed_axioms": "propext, Classical.choice, Quot.sound",
    }
    vals.update(over)
    lines = ["# %s" % A.CENSUS_BEGIN]
    lines += ["%s: %s" % (k, vals[k]) for k in A.CENSUS_KEYS]
    lines.append("# %s" % A.CENSUS_END)
    return "\n".join(lines)


def good_ci():
    return """name: CI
on: [push]
jobs:
  soundness:
    runs-on: [self-hosted, lean]
    timeout-minutes: 45
    steps:
      - uses: actions/checkout@v4
        with:
          persist-credentials: false
          clean: false
      - name: Build and gate
        timeout-minutes: 30
        shell: bash
        run: |
          set -euo pipefail
          lake build Economy
          rc=0
          python3 scripts/audit_axioms.py --check --verify-kernel --slot-wait 900 || rc=$?
          if [ "$rc" -eq 75 ]; then echo "kernel incomplete"; fi
          exit "$rc"
"""


#: The prose-doc contract needs its authorities on disk: a guide that
#: authorises commands is only honest next to the `Makefile` and `lakefile.toml`
#: those commands name, and the miniature repo has to carry both or the fixture
#: measures nothing.
LAKEFILE = """name = "fixture"
version = "0.1.0"
defaultTargets = ["Economy"]

[[require]]
name = "mathlib"
scope = "leanprover-community"
version = "git#v4.35.0-rc4"

[[lean_lib]]
name = "Economy"
"""

MAKEFILE = """.PHONY: proof census

proof:
\t@python3 scripts/audit_axioms.py --check

census:
\t@python3 scripts/audit_axioms.py --write-census
"""

GUIDE = """# CLAUDE.md — fixture guide

The invariant: zero `sorry`, zero user-defined axioms, every theorem
kernel-clean under `[propext, Classical.choice, Quot.sound]`.

## Toolchain

- `lake build Economy` for a full build.
- `make proof` runs the gate; `make census` refreshes the README block.

## The hard rules

1. **No `axiom` keyword.**
2. **No TN placeholders.**
3. **No inflation.**

## The spine

| Module | Role |
|---|---|
| `Foo` | headline results |

- `Bar` — second results.
"""


class Fixture(unittest.TestCase):
    """A miniature repo the gates can be pointed at."""

    def setUp(self):
        self.tmp = tempfile.mkdtemp(prefix="audit-fixture-")
        self.root = self.tmp
        write(os.path.join(self.root, "Economy", "Foo.lean"), CLEAN_MODULE)
        write(os.path.join(self.root, "Economy", "Bar.lean"), OTHER_MODULE)
        self.readme = (
            "# economy\n\n"
            "| Blog claim | Theorem | File |\n"
            "|---|---|---|\n"
            "| \"headline\" | `Economy.Sub.headline_result` | [`Economy/Foo.lean`](x) |\n"
            "| \"second\" | `second_result` | [`Economy/Bar.lean`](x) |\n\n"
            "```text\n" + census_block() + "\n```\n"
        )
        write(os.path.join(self.root, "README.md"), self.readme)
        write(os.path.join(self.root, ".github", "workflows", "ci.yml"), good_ci())
        write(os.path.join(self.root, "lakefile.toml"), LAKEFILE)
        write(os.path.join(self.root, "Makefile"), MAKEFILE)
        write(os.path.join(self.root, "CLAUDE.md"), GUIDE)

    def tearDown(self):
        import shutil
        shutil.rmtree(self.tmp, ignore_errors=True)

    def census(self):
        return A.census(self.root)


class CensusOnFixture(Fixture):

    def test_counts(self):
        c = self.census()
        self.assertEqual(c["counts"], {
            "lean_files": 2,
            "theorem_count": 2,
            "lemma_count": 1,
            "other_decl_count": 1,
            "private_decls": 1,
            "public_kernel_decls": 2,
            "sorry_in_code": 0,
            "native_decide_in_code": 0,
            "user_axioms": 0,
            "placeholders": 0,
        })

    def test_public_kernel_list_skips_privates(self):
        self.assertEqual(sorted(d.full for d in self.census()["public_kernel"]),
                         ["Economy.Sub.headline_result", "Economy.second_result"])

    def test_fixture_readme_is_pinned(self):
        self.assertEqual(A.readme_violations(self.root, self.census()), [])

    def test_fixture_ci_is_clean(self):
        self.assertEqual(A.ci_violations(self.root), [])

    def test_dotted_and_leaf_citations_both_resolve(self):
        c = self.census()
        universe = A.citation_universe(c)
        fulls = sorted({d.full for d in c["decls"] if d.full})
        self.assertTrue(A.citation_resolves("Economy.Sub.headline_result", universe, fulls))
        self.assertTrue(A.citation_resolves("second_result", universe, fulls))
        self.assertFalse(A.citation_resolves("Economy.Sub.not_there_result", universe, fulls))
        # a wrong namespace prefix on a real leaf is not a receipt
        self.assertFalse(A.citation_resolves("Economy.Wrong.second_result", universe, fulls))


class StaleClaims(Fixture):

    def test_missing_census_block_is_reported(self):
        text = "# economy\n\nZero sorry, zero axioms, trust us.\n"
        v = A.readme_violations(self.root, self.census(), readme_text=text)
        self.assertEqual(len(v), 1)
        self.assertIn("audit-census:begin", v[0])

    def test_stale_theorem_count_is_reported(self):
        c = self.census()
        text = self.readme.replace("theorem_count: 2", "theorem_count: 47")
        v = A.readme_violations(self.root, c, readme_text=text)
        self.assertTrue(any("theorem_count" in item and "47" in item for item in v), v)

    def test_missing_key_is_reported(self):
        text = self.readme.replace("native_decide_in_code: 0\n", "")
        v = A.readme_violations(self.root, self.census(), readme_text=text)
        self.assertTrue(any("native_decide_in_code" in item for item in v), v)

    def test_unknown_key_is_reported(self):
        text = self.readme.replace("# " + A.CENSUS_END,
                                   "made_up_count: 9\n# %s" % A.CENSUS_END)
        v = A.readme_violations(self.root, self.census(), readme_text=text)
        self.assertTrue(any("made_up_count" in item for item in v), v)

    def test_deleted_cited_theorem_is_reported(self):
        c = self.census()
        os.remove(os.path.join(self.root, "Economy", "Bar.lean"))
        c2 = A.census(self.root)
        self.assertEqual(c["counts"]["lean_files"], 2)
        v = A.readme_violations(self.root, c2)
        self.assertTrue(any("second_result" in item for item in v), v)

    def test_introduced_sorry_is_a_static_violation(self):
        write(os.path.join(self.root, "Economy", "Bad.lean"),
              "namespace Economy\ntheorem regressed : True := by\n  sorry\nend Economy\n")
        c = A.census(self.root)
        v = A.static_violations(self.root, c)
        self.assertTrue(any("`sorry` in executable code" in item and ":3:" in item for item in v), v)
        self.assertEqual(c["counts"]["sorry_in_code"], 1)
        self.assertTrue(any("sorry_in_code" in item for item in
                            A.readme_violations(self.root, c)), A.readme_violations(self.root, c))

    def test_introduced_axiom_is_a_static_violation(self):
        write(os.path.join(self.root, "Economy", "Bad.lean"),
              "namespace Economy\naxiom assumed_pricethis : True\nend Economy\n")
        v = A.static_violations(self.root, A.census(self.root))
        self.assertTrue(any("user `axiom` declaration" in item for item in v), v)

    def test_empty_corpus_is_not_certified(self):
        empty = tempfile.mkdtemp(prefix="audit-empty-")
        try:
            v = A.static_violations(empty, A.census(empty))
            self.assertTrue(any("would be certifying nothing" in item for item in v), v)
        finally:
            import shutil
            shutil.rmtree(empty, ignore_errors=True)


class ForecastTableParity(Fixture):
    """`forecasts/forecast_table.md` cites receipts by file:line, and a line
    number moves with every edit above the declaration it names. Measured at
    d5fdebc all thirteen numbered citations pointed at prose or unrelated
    tactic lines while the gate stayed green, because nothing read that file.
    This class pins the leg `forecast_violations` added there."""

    def table(self, text):
        write(os.path.join(self.root, "forecasts", "forecast_table.md"), text)
        return A.forecast_violations(self.root, self.census())

    def test_absent_table_is_not_a_violation(self):
        # the fixture has no forecasts dir: an un-published carrier certifies nothing
        self.assertEqual(A.forecast_violations(self.root, self.census()), [])

    def test_exact_line_citation_passes(self):
        # Foo.lean:5 is headline_result, Bar.lean:3 is second_result (measured
        # from the census in the same way the gate measures them)
        v = self.table(
            "# forecasts\n\n"
            "Headline: `headline_result` (`Economy/Foo.lean:5`)\n\n"
            "- `second_result` — `Economy/Bar.lean:3`\n")
        self.assertEqual(v, [])

    def test_dotted_full_name_citation_passes(self):
        v = self.table("`Economy.Sub.headline_result` (`Economy/Foo.lean:5`)\n")
        self.assertEqual(v, [])

    def test_wrapped_citation_resolves_against_the_sentence_above(self):
        v = self.table(
            "claim in this table is dominance: `second_result`\n"
            "(`Economy/Bar.lean:3`). done\n")
        self.assertEqual(v, [])

    def test_stale_line_is_reported_with_the_true_line(self):
        v = self.table("- `headline_result` — `Economy/Foo.lean:99`\n")
        self.assertEqual(len(v), 1, v)
        self.assertIn("`headline_result` at Economy/Foo.lean:99", v[0])
        self.assertIn("measures it at Economy/Foo.lean:5", v[0])

    def test_citation_landing_on_another_declaration_is_reported(self):
        # Foo.lean:7 declares helper_thing, not the cited headline_result
        v = self.table("- `headline_result` — `Economy/Foo.lean:7`\n")
        self.assertEqual(len(v), 1, v)
        self.assertIn("measures it at Economy/Foo.lean:5", v[0])

    def test_wrong_file_for_a_live_name_reports_its_home(self):
        v = self.table("- `headline_result` — `Economy/Bar.lean:3`\n")
        self.assertEqual(len(v), 1, v)
        self.assertIn("measures it at Economy/Foo.lean:5", v[0])

    def test_dead_name_is_reported_as_not_a_live_declaration(self):
        v = self.table("- `no_such_result` — `Economy/Foo.lean:5`\n")
        self.assertEqual(len(v), 1, v)
        self.assertIn("is a live declaration", v[0])

    def test_unknown_file_is_reported(self):
        v = self.table("- `headline_result` — `Economy/Gone.lean:5`\n")
        self.assertEqual(len(v), 1, v)
        self.assertIn("no Lean declarations", v[0])

    def test_bare_line_citation_with_no_name_is_reported(self):
        v = self.table("look here:\n\n(`Economy/Foo.lean:5`)\n")
        self.assertEqual(len(v), 1, v)
        self.assertIn("no named declaration", v[0])

    def test_context_does_not_leak_across_bullets(self):
        # line 3 of Bar.lean declares second_result; citing headline_result
        # there must fail even though a valid citation sits on the line above
        v = self.table(
            "- `second_result` — `Economy/Bar.lean:3`\n"
            "- `headline_result` — `Economy/Bar.lean:3`\n")
        self.assertEqual(len(v), 1, v)
        self.assertIn("`headline_result`", v[0])


class CiInvariants(Fixture):

    def ci(self, text):
        return A.ci_violations(self.root, text=text)

    def test_gate_not_wired(self):
        self.assertTrue(any("never runs in CI" in v for v in self.ci("name: CI\nrun: lake build\n")))

    def test_kernel_mode_required(self):
        text = good_ci().replace("--check --verify-kernel", "--check")
        self.assertTrue(any("--verify-kernel" in v for v in self.ci(text)), self.ci(text))

    def test_destructive_cache_rm_is_refused(self):
        text = good_ci().replace("          python3 scripts",
                                 "          rm -rf \"$HOME/.lean-cache-ci\"\n          python3 scripts")
        self.assertTrue(any("destructive cache command" in v for v in self.ci(text)), self.ci(text))

    def test_or_true_swallows_failure(self):
        text = good_ci().replace("--verify-kernel", "--verify-kernel || true")
        self.assertTrue(any("|| true" in v for v in self.ci(text)), self.ci(text))

    def test_or_true_after_backslash_continuation_is_caught(self):
        # The gate marker and the `|| true` may sit on different physical
        # lines joined by a shell continuation — one command, one verdict.
        text = good_ci().replace(
            "          python3 scripts/audit_axioms.py --check --verify-kernel --slot-wait 900 || rc=$?\n",
            "          python3 scripts/audit_axioms.py --check --verify-kernel \\\n"
            "            --slot-wait 900 || true\n")
        self.assertTrue(any("swallows a gate failure" in v for v in self.ci(text)),
                        self.ci(text))

    def test_gate_command_split_across_continuation_needs_no_pipefail_change(self):
        # A continuation-wrapped but honest gate step stays clean.
        text = good_ci().replace(
            "          python3 scripts/audit_axioms.py --check --verify-kernel --slot-wait 900 || rc=$?\n",
            "          python3 scripts/audit_axioms.py --check --verify-kernel \\\n"
            "            --slot-wait 900 || rc=$?\n")
        self.assertEqual(self.ci(text), [], self.ci(text))

    def test_exit_75_must_be_named_literally(self):
        # `-eq ${rc}` compares the exit code with itself; it never names 75.
        text = good_ci().replace(
            'if [ "$rc" -eq 75 ]; then echo "kernel incomplete"; fi',
            'if [ "$rc" -eq ${rc} ]; then echo "kernel incomplete"; fi')
        self.assertTrue(any("does not name exit 75" in v for v in self.ci(text)),
                        self.ci(text))

    def test_plain_scalar_run_body_is_a_step_command(self):
        # `run:` with the command on the following indented line is still
        # that step's command; a gate hidden there must be seen.
        text = good_ci() + (
            "      - name: Plain gate\n"
            "        timeout-minutes: 5\n"
            "        shell: bash\n"
            "        run:\n"
            "          python3 scripts/audit_axioms.py --check || true\n"
        )
        self.assertTrue(any("swallows a gate failure" in v for v in self.ci(text)),
                        self.ci(text))

    def test_explicit_indent_indicator_keeps_less_indented_lines(self):
        # With `|2`, a content line indented at key_col+2 is content even
        # when the first line is indented deeper.
        bodies = A._extract_run_bodies(
            "- run: |2\n     echo first\n    echo second\n  timeout-minutes: 5\n")
        self.assertEqual(bodies, [" echo first\necho second\n"])

    def test_continue_on_error_is_refused(self):
        text = good_ci().replace("      - name: Build and gate",
                                 "      - name: Build and gate\n        continue-on-error: true")
        self.assertTrue(any("continue-on-error" in v for v in self.ci(text)), self.ci(text))

    def test_unguarded_cache_get_is_refused(self):
        text = good_ci().replace("          python3 scripts",
                                 "          lake exe cache get\n          python3 scripts")
        self.assertTrue(any("symlink preflight" in v for v in self.ci(text)), self.ci(text))

    def test_symlink_guarded_cache_get_passes(self):
        text = good_ci().replace(
            "          python3 scripts",
            "          LINKED=0\n"
            "          for d in .lake/packages/*; do\n"
            "            if [ -L \"$d\" ]; then LINKED=1; fi\n"
            "          done\n"
            "          if [ \"$LINKED\" = 0 ]; then lake exe cache get; fi\n"
            "          python3 scripts")
        self.assertEqual(self.ci(text), [])

    def test_cache_get_mentioned_in_a_comment_is_not_a_call(self):
        text = good_ci().replace(
            "      - name: Build and gate",
            "      - name: Explain\n        shell: bash\n        run: |\n"
            "          set -euo pipefail\n"
            "          # lake exe cache get would write through a symlinked prefix\n"
            "      - name: Build and gate")
        self.assertEqual(self.ci(text), [])

    def test_missing_persist_credentials(self):
        text = good_ci().replace("          persist-credentials: false\n", "")
        self.assertTrue(any("persist credentials" in v for v in self.ci(text)), self.ci(text))

    def test_multi_line_step_without_pipefail(self):
        text = good_ci().replace("          set -euo pipefail\n", "")
        self.assertTrue(any("set -euo pipefail" in v for v in self.ci(text)), self.ci(text))

    def test_single_line_step_needs_no_pipefail(self):
        text = good_ci() + (
            "      - run: lake build Economy\n"
            "        timeout-minutes: 10\n"
        )
        self.assertEqual(self.ci(text), [])

    def test_checkout_without_clean_false_is_refused(self):
        text = good_ci().replace("          clean: false\n", "")
        self.assertTrue(any("clean: false" in v for v in self.ci(text)), self.ci(text))

    def test_second_job_checkout_without_clean_false_is_refused(self):
        text = good_ci() + (
            "  native-trust:\n"
            "    runs-on: [self-hosted, lean]\n"
            "    timeout-minutes: 10\n"
            "    steps:\n"
            "      - uses: actions/checkout@v4\n"
            "        with:\n"
            "          persist-credentials: false\n"
        )
        self.assertTrue(any("clean: false" in v for v in self.ci(text)), self.ci(text))

    def test_slot_stance_is_required(self):
        # Without a stance a busy host turns the kernel gate red for queueing
        # (rc=75 refusal), and the refusal is not a soundness violation.
        text = good_ci().replace(" --slot-wait 900", "")
        self.assertTrue(any("no stance on the build slot" in v for v in self.ci(text)),
                        self.ci(text))

    def test_no_slot_is_a_stance_too(self):
        text = good_ci().replace(" --slot-wait 900", " --no-slot")
        self.assertEqual(self.ci(text), [])

    def test_backticks_in_a_quoted_echo_are_refused(self):
        # `echo "Skipping `lake exe cache get`..."` looks like a message and is
        # a command substitution: the guarded call runs inside the skip branch.
        text = good_ci().replace(
            "          python3 scripts",
            "          echo \"Skipping `lake exe cache get`: read-only\"\n"
            "          python3 scripts")
        self.assertTrue(any("execute as a command" in v for v in self.ci(text)),
                        self.ci(text))

    def test_lean_action_is_refused(self):
        # The cache call is inside the action, so the file's own preflight
        # cannot cover it, and the runner cannot see the symlink it writes
        # through. This is what cancelled run 43527300771 at 30 minutes.
        text = good_ci() + "      - uses: leanprover/lean-action@v1\n"
        self.assertTrue(any("leanprover/lean-action" in v for v in self.ci(text)),
                        self.ci(text))

    def test_lean_action_named_only_in_a_comment_is_not_a_call(self):
        text = good_ci().replace(
            "      - name: Build and gate",
            "      # leanprover/lean-action would seed the cache unguarded\n"
            "      - name: Build and gate")
        self.assertEqual(self.ci(text), [])

    def test_a_retry_on_a_non_gate_command_is_not_a_swallowed_verdict(self):
        # `|| true` is a defect when it guards a verdict. On a `git fetch`
        # before a read from another repo's object store it is just a retry,
        # and refusing it here would make this gate red over a sibling lane's
        # step that cannot hide a soundness failure.
        text = good_ci().replace(
            "          python3 scripts",
            "          git -C \"$HOME/reality\" fetch -q origin main 2>/dev/null || true\n"
            "          python3 scripts")
        self.assertEqual(self.ci(text), [])

    def test_a_non_gate_step_may_skip_pipefail(self):
        text = good_ci().replace(
            "      - name: Build and gate",
            "      - name: Report\n        shell: bash\n        run: |\n"
            "          set -u\n          echo built\n"
            "      - name: Build and gate")
        self.assertEqual(self.ci(text), [])

    def test_sibling_ratchet_job_coexists(self):
        """The native-trust ratchet job that landed on main beside this gate."""
        sibling = """      - name: Native-trust census ratchet
        timeout-minutes: 10
        shell: bash
        run: |
          set -euo pipefail
          R="${REALITY_CHECKOUT:-$HOME/reality}"
          CENSUS="${RUNNER_TEMP:-/tmp}/native_decide_census.py"
          git -C "$R" fetch -q origin main 2>/dev/null || true
          if git -C "$R" show origin/main:scripts/native_decide_census.py > "$CENSUS" 2>/dev/null \\
              && grep -q -- '--ratchet' "$CENSUS"; then
            python3 "$CENSUS" --self-test
            python3 "$CENSUS" --root "$GITHUB_WORKSPACE" --ratchet baseline.json
            exit "${PIPESTATUS[0]}"
          else
            echo "::warning::census UNMEASURED on this runner"
          fi
"""
        text = good_ci().replace("      - name: Build and gate",
                                 sibling + "      - name: Build and gate")
        self.assertEqual(self.ci(text), [])

    def test_gate_step_without_timeout_minutes_is_refused(self):
        text = good_ci().replace("        timeout-minutes: 30\n", "")
        self.assertTrue(any("step-level timeout-minutes" in v for v in self.ci(text)),
                        self.ci(text))

    def test_kernel_step_without_exit_75_is_refused(self):
        text = good_ci().replace('if [ "$rc" -eq 75 ]; then echo "kernel incomplete"; fi\n', "")
        self.assertTrue(any("exit 75" in v for v in self.ci(text)), self.ci(text))


# --------------------------------------------------------------------------
# Prose-doc contract
# --------------------------------------------------------------------------


class GuideContract(Fixture):
    """CLAUDE.md is an assistant's operating manual, and it is read RAW.

    Measured at aeeca347 (origin/main): its headline build command was
    `lake build economy` while `lakefile.toml` declares one library, `Economy`
    — Lake resolves a bare name as a target, case-sensitively, so the first
    command the guide authorises does not exist. Fifteen lines across
    CLAUDE.md and README.md also carried the literal two-character sequence
    `\\'`, and the guide listed the rule numbers this very gate cites in its
    violation messages with nothing checking that the numbers still line up.
    No leg of the old gate read a word of it. This class pins each leg of
    `guide_violations`, including the boundaries it deliberately does not
    cross: a sentence is not a command, a shell escape is not residue, and the
    generated census block is the one sanctioned copy of a count.
    """

    def guide(self, text, **kw):
        write(os.path.join(self.root, "CLAUDE.md"), text)
        return A.guide_violations(self.root, **kw)

    def only(self, violations, needle):
        return [x for x in violations if needle in x]

    def test_fixture_guide_is_clean(self):
        self.assertEqual(A.guide_violations(self.root), [])

    def test_missing_guide_is_reported(self):
        os.remove(os.path.join(self.root, "CLAUDE.md"))
        v = A.guide_violations(self.root)
        self.assertEqual(len(v), 1, v)
        self.assertIn("CLAUDE.md is missing", v[0])

    def test_undeclared_lake_target_is_named_with_the_declared_one(self):
        # The aeeca347 defect, reproducible: a case-twin of a real target.
        v = self.guide(GUIDE.replace("`lake build Economy`", "`lake build economy`"))
        hits = self.only(v, "lake build economy")
        self.assertEqual(len(hits), 1, v)
        self.assertIn("case-sensitive", hits[0])
        self.assertIn("`economy` differs from `Economy` by case alone", hits[0])
        self.assertIn("lake build Economy", hits[0])

    def test_package_path_and_flag_forms_are_not_target_names(self):
        for tok in ("@fixture/Economy", "Economy/Foo.lean", "+Economy", "-j"):
            v = self.guide(GUIDE.replace("`lake build Economy`", "`lake build %s`" % tok))
            self.assertEqual(self.only(v, "lake build"), [], tok)

    def test_unreadable_lake_authority_is_named_not_skipped(self):
        os.remove(os.path.join(self.root, "lakefile.toml"))
        v = A.guide_violations(self.root)
        hits = self.only(v, "authority is unreadable")
        self.assertEqual(len(hits), 1, v)
        self.assertIn("no lakefile.toml", hits[0])

    def test_unknown_make_rule_is_reported_with_the_rules_that_exist(self):
        v = self.guide(GUIDE.replace("`make proof`", "`make proofs`"))
        hits = self.only(v, "make proofs")
        self.assertEqual(len(hits), 1, v)
        self.assertIn("census, proof", hits[0])

    def test_a_sentence_about_making_is_not_a_make_command(self):
        # "does this change make the math clearer" is prose; the guide says it.
        text = GUIDE + "\nAsk whether a change make the math clearer, or make\n"
        self.assertEqual(self.only(self.guide(text), "make"), [])

    def test_dead_spine_module_is_reported_from_table_and_bullet(self):
        v = self.guide(GUIDE.replace("| `Foo` |", "| `Foobar` |"))
        hits = self.only(v, "Economy/Foobar.lean")
        self.assertEqual(len(hits), 1, v)
        self.assertIn("edits nothing", hits[0])
        v = self.guide(GUIDE.replace("- `Bar` —", "- `Baz` —"))
        self.assertEqual(len(self.only(v, "Economy/Baz.lean")), 1, v)

    def test_dead_spine_theorem_is_reported_from_table_and_bullet(self):
        # A real module citing a typoed or private declaration name must fail
        # (caught `sigmoidToRho_pos_iff` vs `sigmaToRho_pos_iff` in CLAUDE.md).
        valid = (
            GUIDE
            .replace("| `Foo` | headline results |",
                     "| `Foo` | headline results | `headline_result` |")
            .replace("- `Bar` — second results.",
                     "- `Bar` — `(a + b)` nest. Keystone: `second_result`.")
        )
        self.assertEqual(self.guide(valid), [])
        bad_row = GUIDE.replace(
            "| `Foo` | headline results |",
            "| `Foo` | headline results | `headline_result`, `no_such_thm` |",
        )
        hits = self.only(self.guide(bad_row), "no_such_thm")
        self.assertEqual(len(hits), 1, hits)
        self.assertIn("Economy/Foo.lean", hits[0])
        bad_bullet = GUIDE.replace(
            "- `Bar` — second results.",
            "- `Bar` — second results. Keystone: `missing_keystone`.",
        )
        hits = self.only(self.guide(bad_bullet), "missing_keystone")
        self.assertEqual(len(hits), 1, hits)
        self.assertIn("Economy/Bar.lean", hits[0])
        # A private lemma is not part of the public spine API.
        priv_row = GUIDE.replace(
            "| `Foo` | headline results |",
            "| `Foo` | headline results | `helper` |",
        )
        hits = self.only(self.guide(priv_row), "helper")
        self.assertEqual(len(hits), 1, hits)

    def test_gate_rule_citation_must_still_be_a_numbered_rule(self):
        self.assertEqual(self.guide(GUIDE, gate_source="banned (hard rule 2)"), [])
        v = self.guide(GUIDE, gate_source="banned (hard rule 7) and (hard rule 2)")
        hits = self.only(v, "hard rule 7")
        self.assertEqual(len(hits), 1, v)
        self.assertIn("1, 2, 3", hits[0])

    def test_gone_invariant_word_is_reported(self):
        v = self.guide(GUIDE.replace("kernel-clean under `[propext, "
                                     "Classical.choice, Quot.sound]`",
                                     "kernel-clean"))
        self.assertEqual(len(self.only(v, "no longer states the invariant")), 1, v)

    def test_escaped_quote_residue_is_reported_inside_a_fence_too(self):
        text = (GUIDE + "\nIf it doesn\\'t, you have work to do.\n\n"
                "```bash\nmake proof  # won\\'t be skipped\n```\n")
        v = self.guide(text)
        self.assertEqual(len(self.only(v, "quoting residue")), 2, v)

    def test_a_real_shell_escape_is_not_residue(self):
        text = GUIDE + "\n```bash\necho 'it\\'s a guard'\n```\n"
        self.assertEqual(self.only(self.guide(text), "quoting residue"), [])

    def test_hand_typed_count_is_reported_in_prose_only(self):
        v = self.guide(GUIDE + "\nThe corpus has 325 theorems.\n")
        hits = self.only(v, "hand-typed count")
        self.assertEqual(len(hits), 1, v)
        self.assertIn("325 theorems", hits[0])
        # A fence is the machine's copy and an inline span is expected output:
        # neither is a claim the guide is hand-typing.
        text = (GUIDE + "\n```text\naxioms: 3\n```\n"
                "verify that the output shows `sorry: 0   axioms: 0`\n")
        self.assertEqual(self.only(self.guide(text), "hand-typed count"), [])

    def test_split_markdown_separates_the_two_surfaces(self):
        # Every leg above decides what a line MEANS by which surface it is on,
        # so the split itself is the contract: a fence is a command, a backtick
        # span is a command inside a sentence, and line numbers survive both.
        text = "# t\n\nrun `make proof` here\n\n```bash\nmake proof\n```\nlast\n"
        prose, cmds = A.split_markdown(text)
        self.assertEqual([n for n, _ in prose], [1, 2, 3, 4, 8])
        self.assertIn((3, "make proof"), cmds)
        self.assertIn((6, "make proof"), cmds)
        self.assertNotIn(5, [n for n, _ in prose])
        self.assertEqual(A.strip_inline_code("run `make proof` here"), "run   here")

    def test_evaluate_runs_the_leg_and_the_switch_opts_out(self):
        write(os.path.join(self.root, "CLAUDE.md"),
              GUIDE.replace("`lake build Economy`", "`lake build economy`"))
        rc, _, report = A.evaluate(self.root)
        self.assertEqual(rc, 1)
        self.assertEqual(len(self.only(report["violations"], "lake build economy")), 1)
        rc, _, report = A.evaluate(self.root, skip_guide=True)
        self.assertEqual((rc, report["violations"]), (0, []), report["violations"])
        self.assertEqual(
            A.main(["--root", self.root, "--check", "--quiet", "--skip-guide"]), 0)


# --------------------------------------------------------------------------
# Kernel output handling
# --------------------------------------------------------------------------


class ProbeParsing(unittest.TestCase):

    def test_axiom_list_line(self):
        out = "Economy.foo depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        found, unknown, errors = A.parse_probe_output(out)
        self.assertEqual(found, {"Economy.foo": ["propext", "Classical.choice", "Quot.sound"]})
        self.assertEqual((unknown, errors), ([], []))

    def test_quoted_name_line_matches_the_435_compiler_format(self):
        out = "'Economy.foo' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
        found, _u, _e = A.parse_probe_output(out)
        self.assertEqual(list(found), ["Economy.foo"])

    def test_quoted_no_axiom_line(self):
        out = "'Economy.bar' does not depend on any axioms\n"
        found, _u, _e = A.parse_probe_output(out)
        self.assertEqual(found, {"Economy.bar": []})

    def test_single_axiom_line(self):
        found, _u, _e = A.parse_probe_output("'Economy.baz' depends on axioms: [propext]\n")
        self.assertEqual(found, {"Economy.baz": ["propext"]})

    def test_no_axiom_line(self):
        found, _u, _e = A.parse_probe_output("Economy.bar does not depend on any axioms\n")
        self.assertEqual(found, {"Economy.bar": []})

    def test_sorryax_line(self):
        found, _u, _e = A.parse_probe_output("Economy.bad depends on axioms: [sorryAx]\n")
        self.assertEqual(found["Economy.bad"], ["sorryAx"])

    def test_unknown_identifier_line(self):
        out = ("Economy/Probe.lean:3:0: error: unknown identifier 'Economy.gone'\n"
               "Economy.still depends on axioms: [propext]\n")
        found, unknown, errors = A.parse_probe_output(out)
        self.assertEqual(unknown, ["Economy.gone"])
        self.assertEqual(list(found), ["Economy.still"])
        self.assertEqual(errors, [])

    def test_unknown_constant_line(self):
        found, unknown, errors = A.parse_probe_output(
            "Probe.lean:1:0: error: unknown constant 'Economy.gone'\n")
        self.assertEqual(unknown, ["Economy.gone"])
        self.assertEqual((found, errors), ({}, []))

    def test_unknown_guillemet_name_is_not_truncated(self):
        _f, unknown, _e = A.parse_probe_output(
            "error: unknown identifier '«my theorem»'\n")
        self.assertEqual(unknown, ["«my theorem»"])

    def test_truncated_axiom_list_is_an_error_not_clean(self):
        # A line cut off mid-list must never be recorded as "no axioms":
        # that would certify a declaration the kernel never finished answering
        # for. It is an error, and the name stays unanswered.
        for out in ("T depends on axioms:\n",
                    "T depends on axioms: [\n",
                    "T depends on axioms: [propext,\n",
                    "T depends on axioms: [propext]]\n"):
            found, unknown, errors = A.parse_probe_output(out)
            self.assertEqual(found, {}, out)
            self.assertEqual(unknown, [], out)
            self.assertEqual(len(errors), 1, out)

    def test_empty_axiom_list_is_a_clean_answer(self):
        found, unknown, errors = A.parse_probe_output("T depends on axioms: []\n")
        self.assertEqual(found, {"T": []})
        self.assertEqual((unknown, errors), ([], []))

    def test_multiline_wrapped_axiom_list_is_parsed(self):
        # Lean 4's pretty-printer wraps `#print axioms` across indented lines
        # when the declaration name pushes the bracket list past `pp.width`.
        out = (
            "'Economy.fromCalibration_calBaseline_matches_metrBaselineScenario' "
            "depends on axioms: [propext,\n"
            " Classical.choice,\n"
            " Quot.sound]\n"
            "'Economy.wrapped_before_bracket' depends on axioms:\n"
            "  [propext,\n"
            "   Quot.sound]\n"
            "'Economy.short' depends on axioms: [propext]\n"
        )
        found, unknown, errors = A.parse_probe_output(out)
        self.assertEqual(found, {
            "Economy.fromCalibration_calBaseline_matches_metrBaselineScenario": [
                "propext", "Classical.choice", "Quot.sound"
            ],
            "Economy.wrapped_before_bracket": ["propext", "Quot.sound"],
            "Economy.short": ["propext"],
        })
        self.assertEqual((unknown, errors), ([], []))

    def test_truncated_multiline_list_before_next_decl_still_fails_closed(self):
        out = (
            "'Economy.trunc' depends on axioms: [propext,\n"
            " Classical.choice,\n"
            "'Economy.ok' depends on axioms: [propext]\n"
        )
        found, unknown, errors = A.parse_probe_output(out)
        self.assertEqual(found, {"Economy.ok": ["propext"]})
        self.assertEqual(unknown, [])
        self.assertEqual(len(errors), 1)

    def test_trailing_comma_or_uncomma_separated_list_is_rejected(self):
        for out in (
            "T depends on axioms: [propext,]\n",
            "T depends on axioms: [propext\n Classical.choice]\n",
        ):
            found, unknown, errors = A.parse_probe_output(out)
            self.assertEqual(found, {}, out)
            self.assertEqual(unknown, [], out)
            self.assertEqual(len(errors), 1, out)

    def test_unicode_and_qualified_names(self):
        out = "Economy.Sub.lemma₁ depends on axioms: [propext]\n"
        found, _u, _e = A.parse_probe_output(out)
        self.assertEqual(list(found), ["Economy.Sub.lemma₁"])

    def test_probe_source_is_a_plain_lean_file(self):
        src = A.build_probe_source(["a.b", "c.d"])
        self.assertEqual(src.splitlines()[0], "import Economy")
        self.assertEqual(src.splitlines()[1:],
                         ["#print axioms a.b", "#print axioms c.d"])


LAKE_SHIM = '''#!/usr/bin/env python3
"""Stand in for `lake -d ROOT env lean PROBE`: answer probes from canned text."""
import sys

DROP = %(drop)r
EXTRA = %(extra)r

probe = sys.argv[-1]
for line in open(probe, encoding="utf-8"):
    line = line.strip()
    if not line.startswith("#print axioms "):
        continue
    name = line.split(" ", 2)[2]
    if name in DROP:
        print("AxiomProbe.lean:1:0: error: unknown identifier '%%s'" %% name)
        continue
    # Lean 4.35 prints the declaration name in single quotes.
    if EXTRA:
        print("'%%s' depends on axioms: [propext, Classical.choice, Quot.sound, %%s]" %% (name, EXTRA))
    else:
        print("'%%s' depends on axioms: [propext, Classical.choice, Quot.sound]" %% name)
'''


def make_lake_shim(dirpath, extra_axiom=None, drop=None):
    """A fake `lake` that answers probes from the file it is handed.

    Args are `lake -d ROOT env lean -D opt... PROBE`; the probe path is the
    last one, which is what the shim echoes against.
    """
    script = os.path.join(dirpath, "lake")
    write(script, LAKE_SHIM % {"drop": list(drop or []), "extra": extra_axiom or ""})
    os.chmod(script, 0o755)
    return script


class KernelAudit(Fixture):

    def names(self):
        return [d.full for d in self.census()["public_kernel"]]

    def test_shim_answers_every_declaration(self):
        tmp = tempfile.mkdtemp(prefix="shim-")
        try:
            lake = make_lake_shim(tmp)
            found, unknown, errors, notes = A.run_kernel_audit(
                self.root, self.names(), lake=lake, batch=1)
            self.assertEqual(sorted(found), sorted(self.names()))
            self.assertEqual((unknown, errors, notes), ([], [], []))
        finally:
            import shutil
            shutil.rmtree(tmp, ignore_errors=True)

    def test_batching_splits_probes(self):
        tmp = tempfile.mkdtemp(prefix="shim-")
        try:
            lake = make_lake_shim(tmp)
            names = ["n%d_result" % i for i in range(5)]
            found, _u, _e, _n = A.run_kernel_audit(
                self.root, names, lake=lake, batch=2, tmpdir=tmp)
            self.assertEqual(len(found), 5)
            probes = sorted(f for f in os.listdir(tmp) if f.startswith("AxiomProbe"))
            self.assertEqual(probes, ["AxiomProbe1.lean", "AxiomProbe2.lean",
                                      "AxiomProbe3.lean"])
            with open(os.path.join(tmp, probes[0]), encoding="utf-8") as fh:
                self.assertEqual(fh.read().splitlines(),
                                 ["import Economy", "#print axioms n0_result",
                                  "#print axioms n1_result"])
        finally:
            import shutil
            shutil.rmtree(tmp, ignore_errors=True)

    def test_missing_toolchain_is_not_success(self):
        with self.assertRaises(RuntimeError):
            A.run_kernel_audit(self.root, self.names(), lake="/nonexistent/lake")

    def test_extra_axiom_is_a_violation(self):
        tmp = tempfile.mkdtemp(prefix="shim-")
        try:
            lake = make_lake_shim(tmp, extra_axiom="mySecretAxiom")
            c = self.census()
            found, unknown, errors, notes = A.run_kernel_audit(
                self.root, [d.full for d in c["public_kernel"]], lake=lake, batch=10)
            v = A.kernel_violations(c, found, unknown, errors, notes)
            self.assertTrue(any("mySecretAxiom" in item for item in v), v)
        finally:
            import shutil
            shutil.rmtree(tmp, ignore_errors=True)

    def test_unknown_declaration_is_a_violation(self):
        tmp = tempfile.mkdtemp(prefix="shim-")
        try:
            lake = make_lake_shim(tmp, drop=["Economy.second_result"])
            c = self.census()
            found, unknown, errors, notes = A.run_kernel_audit(
                self.root, [d.full for d in c["public_kernel"]], lake=lake, batch=10)
            v = A.kernel_violations(c, found, unknown, errors, notes)
            self.assertTrue(any("not a live declaration" in item for item in v), v)
            self.assertTrue(any("no `#print axioms` answer" in item for item in v), v)
        finally:
            import shutil
            shutil.rmtree(tmp, ignore_errors=True)

    def test_clean_profile_has_no_violations(self):
        tmp = tempfile.mkdtemp(prefix="shim-")
        try:
            lake = make_lake_shim(tmp)
            c = self.census()
            found, unknown, errors, notes = A.run_kernel_audit(
                self.root, [d.full for d in c["public_kernel"]], lake=lake, batch=10)
            self.assertEqual(A.kernel_violations(c, found, unknown, errors, notes), [])
        finally:
            import shutil
            shutil.rmtree(tmp, ignore_errors=True)

    def test_silent_batch_is_noticed(self):
        tmp = tempfile.mkdtemp(prefix="shim-")
        try:
            quiet = os.path.join(tmp, "lake")
            write(quiet, "#!/bin/sh\nexit 0\n")
            os.chmod(quiet, 0o755)
            c = self.census()
            found, unknown, errors, notes = A.run_kernel_audit(
                self.root, [d.full for d in c["public_kernel"]], lake=quiet, batch=10)
            self.assertEqual(found, {})
            self.assertTrue(notes)
            self.assertTrue(A.kernel_violations(c, found, unknown, errors, notes))
        finally:
            import shutil
            shutil.rmtree(tmp, ignore_errors=True)


# --------------------------------------------------------------------------
# CLI
# --------------------------------------------------------------------------


class CommandLine(Fixture):

    def test_check_is_clean_on_a_pinned_fixture(self):
        rc, c, report = A.evaluate(self.root)
        self.assertEqual((rc, report["violations"]), (0, []), report["violations"])
        self.assertFalse(report["kernel"])

    def test_json_report_shape(self):
        out = os.path.join(self.root, "report.json")
        rc = A.main(["--root", self.root, "--check", "--quiet", "--json", out])
        self.assertEqual(rc, 0)
        with open(out, encoding="utf-8") as fh:
            payload = json.load(fh)
        self.assertTrue(payload["clean"])
        self.assertEqual(payload["counts"]["lean_files"], 2)
        self.assertEqual(payload["allowed_axioms"], list(A.ALLOWED_AXIOMS))
        self.assertFalse(payload["kernel_verified"])

    def test_kernel_flag_flips_the_report(self):
        tmp = tempfile.mkdtemp(prefix="shim-")
        try:
            lake = make_lake_shim(tmp)
            out = os.path.join(self.root, "kreport.json")
            rc = A.main(["--root", self.root, "--check", "--verify-kernel", "--lake", lake,
                         "--quiet", "--json", out])
            self.assertEqual(rc, 0)
            with open(out, encoding="utf-8") as fh:
                payload = json.load(fh)
            self.assertTrue(payload["kernel_verified"])
            self.assertEqual(payload["kernel_declarations_checked"], 2)
            self.assertEqual(payload["public_kernel_decls"], 2)
        finally:
            import shutil
            shutil.rmtree(tmp, ignore_errors=True)

    def test_missing_lake_exits_2_not_0(self):
        rc = A.main(["--root", self.root, "--check", "--verify-kernel",
                     "--lake", "/nonexistent/lake", "--quiet"])
        self.assertEqual(rc, 2)

    def test_print_census_output_is_reparseable(self):
        text = A.print_census_block(self.root)
        block = A.parse_census_block(text)
        self.assertEqual(set(block), set(A.CENSUS_KEYS))
        self.assertEqual(block["lean_files"], "2")

    def test_default_root_is_the_repository(self):
        self.assertTrue(os.path.isfile(os.path.join(REPO_ROOT, "Economy.lean")))


# --------------------------------------------------------------------------
# Census refresh
# --------------------------------------------------------------------------


class CensusRefresh(Fixture):

    def readme_path(self):
        return os.path.join(self.root, "README.md")

    def test_write_census_repairs_a_stale_block(self):
        path = self.readme_path()
        write(path, self.readme.replace("theorem_count: 2", "theorem_count: 999"))
        stale = A.readme_violations(self.root, A.census(self.root))
        self.assertTrue(any("theorem_count" in item and "999" in item for item in stale), stale)
        A.write_census_block(self.root)
        self.assertEqual(A.readme_violations(self.root, A.census(self.root)), [])

    def test_write_census_is_idempotent(self):
        path = self.readme_path()
        first = A.write_census_block(self.root)
        with open(path, encoding="utf-8") as fh:
            after_first = fh.read()
        second = A.write_census_block(self.root)
        with open(path, encoding="utf-8") as fh:
            after_second = fh.read()
        self.assertEqual(first, second)
        self.assertEqual(after_first, after_second)

    def test_write_census_refuses_a_readme_without_markers(self):
        write(self.readme_path(), "# economy\n\nNothing pinned here.\n")
        with self.assertRaises(SystemExit):
            A.write_census_block(self.root)

    def test_write_census_keeps_the_prose_around_the_block(self):
        A.write_census_block(self.root)
        with open(self.readme_path(), encoding="utf-8") as fh:
            text = fh.read()
        self.assertIn("headline_result", text)
        self.assertIn("```text\n# %s" % A.CENSUS_BEGIN, text)
        self.assertTrue(text.rstrip().endswith("```"))


# --------------------------------------------------------------------------
# Citation extraction
# --------------------------------------------------------------------------


class CitationExtraction(unittest.TestCase):

    def test_plumbing_words_and_paths_are_not_citations(self):
        text = ("uses `sorry`, `native_decide`, `axiom`, `Mathlib.Tactic`, "
                "`propext`, `Classical.choice`, `Quot.sound`, `Economy/Basic.lean`, "
                "`audit_axioms.py`, `--verify-kernel`, `make census`, `lean_files`\n")
        self.assertEqual(A.readme_citations(text), [])

    def test_theorem_shaped_names_are_citations(self):
        text = "| claim | `Economy.Sub.headline_result` | file |\nalso `second_result`\n"
        self.assertEqual(A.readme_citations(text),
                         ["Economy.Sub.headline_result", "second_result"])

    def test_probe_command_name_is_a_citation(self):
        text = "printf ... #print axioms Economy.pipeline_metr_horizon_36mo ...'\n"
        self.assertEqual(A.readme_citations(text), ["Economy.pipeline_metr_horizon_36mo"])


# --------------------------------------------------------------------------
# The real corpus
# --------------------------------------------------------------------------


class RealCorpus(unittest.TestCase):

    def test_head_is_clean_and_pinned(self):
        rc, c, report = A.evaluate(REPO_ROOT)
        self.assertEqual(report["violations"], [], report["violations"])
        self.assertEqual(rc, 0)
        self.assertEqual(c["counts"]["sorry_in_code"], 0)
        self.assertEqual(c["counts"]["native_decide_in_code"], 0)
        self.assertEqual(c["counts"]["user_axioms"], 0)
        self.assertGreaterEqual(c["counts"]["public_kernel_decls"], 200)

    def test_readme_cites_the_headline_theorems(self):
        c = A.census(REPO_ROOT)
        path = os.path.join(REPO_ROOT, "README.md")
        with open(path, encoding="utf-8") as fh:
            cites = A.readme_citations(fh.read())
        universe = A.citation_universe(c)
        fulls = sorted({d.full for d in c["decls"] if d.full})
        for nm in ("pipeline_metr_horizon_36mo",
                   "SolowGrowth.ghost_gdp_constant_labor",
                   "metr_fast_dominates_baseline"):
            self.assertIn(nm, cites)
            self.assertTrue(A.citation_resolves(nm, universe, fulls), nm)

    def test_ci_yaml_wires_the_gate(self):
        self.assertEqual(A.ci_violations(REPO_ROOT), [])

    def test_prose_doc_contract_is_pinned_at_head(self):
        """The guide is the surface an assistant reads first, and at aeeca347 it
        was the one surface nothing read: it authorised `lake build economy`,
        a target Lake cannot resolve (the corpus declares `Economy`), and it
        carried `\\'` residue on ten lines, five more in the README. Both are
        red here if they come back, so the next case-twin command is caught by
        `make audit` rather than by a reader whose build refuses to start."""
        self.assertEqual(A.guide_violations(REPO_ROOT), [])
        guide = A.read_text(os.path.join(REPO_ROOT, A.GUIDE_REL))
        self.assertIn("lake build Economy", guide)
        self.assertNotIn("\\'", guide)

    def test_subprocess_exit_codes(self):
        ok = subprocess.run([sys.executable, os.path.join(SCRIPT_DIR, "audit_axioms.py"),
                             "--root", REPO_ROOT, "--check", "--quiet"],
                            capture_output=True, text=True)
        self.assertEqual(ok.returncode, 0, ok.stdout + ok.stderr)


# --------------------------------------------------------------------------
# Host fairness: the build-slot lease around `lake env lean`
# --------------------------------------------------------------------------
#
# `lake` consults the estate slot table for `lake build` only; `lake env lean`
# walks straight past it and fans out per-core `lean` children that no gated
# caller can preempt. So the kernel pass asks for a slot per probe batch and
# releases it between batches. These tests patch `audit_axioms.subprocess`,
# which keeps them off the host's real slot table and off `timeout(1)`, so the
# argv is asserted exactly instead of skipped on a machine without coreutils.


class FakeSubprocess(object):
    """Answers the two things the audit runs: the slot adapter and `lake`."""

    HELD = "RESULT slot=1 outcome=acquired max=2 waited=0"
    DISABLED = "RESULT slot=-1 outcome=disabled max=0 waited=0"
    # `audit_axioms` names these two through the module it is handed.
    TimeoutExpired = subprocess.TimeoutExpired
    CompletedProcess = subprocess.CompletedProcess

    def __init__(self, acquire_rc=0, acquire_out=None, probe_rc=0,
                 wall_above=None):
        self.acquire_rc = acquire_rc
        self.acquire_out = acquire_out
        self.probe_rc = probe_rc
        # A batch with MORE than this many `#print axioms` lines is killed by the
        # wall bound instead of answered — the shape of a busy host, where a big
        # probe is the one that runs out of clock.
        self.wall_above = wall_above
        self.verbs = []          # "acquire" / "release", in order
        self.acquire_argv = None
        self.release_argv = None
        self.probes = []         # argv of every batch, in order

    # -- installed in place of the subprocess module -----------------------

    def run(self, argv, **kwargs):
        return self(argv, **kwargs)

    def __call__(self, argv, **_kwargs):
        argv = [str(a) for a in argv]
        if len(argv) > 2 and argv[1].endswith("slot.py"):
            return self._slot(argv)
        return self._lake(argv)

    def _slot(self, argv):
        verb = argv[2]
        self.verbs.append(verb)
        if verb == "acquire":
            self.acquire_argv = argv
            out = self.acquire_out if self.acquire_out is not None else self.HELD
            return subprocess.CompletedProcess(argv, self.acquire_rc, out + "\n", "")
        self.release_argv = argv
        return subprocess.CompletedProcess(argv, 0, "", "")

    def _lake(self, argv):
        self.probes.append(argv)
        probe = argv[-1]
        lines = []
        try:
            with open(probe, encoding="utf-8") as fh:
                body = fh.read().splitlines()
        except OSError:
            body = []
        for line in body:
            if line.startswith("#print axioms "):
                lines.append("'%s' depends on axioms: "
                             "[propext, Classical.choice, Quot.sound]"
                             % line.split(" ", 2)[2])
        if self.wall_above is not None and len(lines) > self.wall_above:
            # timeout(1) kills it: rc 124, and whatever it had printed so far.
            return subprocess.CompletedProcess(
                argv, 124, "\n".join(lines[:1]), "killed by the wall bound")
        return subprocess.CompletedProcess(argv, self.probe_rc, "\n".join(lines), "")


class SubprocessPatched(unittest.TestCase):
    """Base class: tmpdir fixtures plus the fake subprocess, no real spawns."""

    def setUp(self):
        import shutil
        self.tmp = tempfile.mkdtemp(prefix="lease-")
        self.addCleanup(shutil.rmtree, self.tmp, True)
        # `write` makes the parent directory; these only have to exist, since
        # nothing is executed any more.
        self.adapter = write(os.path.join(self.tmp, "slot.py"), "#!/bin/sh\n")
        self.lake = write(os.path.join(self.tmp, "lake"), "#!/bin/sh\n")
        self.probe_dir = os.path.join(self.tmp, "probes")
        os.makedirs(self.probe_dir)
        self.real_subprocess = A.subprocess
        self.addCleanup(setattr, A, "subprocess", self.real_subprocess)

    def install(self, **kw):
        self.fake = FakeSubprocess(**kw)
        A.subprocess = self.fake
        return self.fake

    def lease(self, **kw):
        kw.setdefault("script", self.adapter)
        kw.setdefault("locks_dir", self.tmp)
        kw.setdefault("log", lambda msg: None)
        return A.BuildSlot(self.tmp, **kw)

    def audit(self, names=("Economy.a",), **kw):
        kw.setdefault("lake", self.lake)
        kw.setdefault("tmpdir", self.probe_dir)
        kw.setdefault("slot_script", self.adapter)
        return A.run_kernel_audit(self.tmp, list(names), **kw)


class BuildSlotLease(SubprocessPatched):

    def test_acquire_then_release_argv(self):
        fake = self.install()
        lease = self.lease()
        lease.acquire()
        self.assertTrue(lease.held)
        self.assertIn("slot=1", lease.note)
        lease.release()
        self.assertFalse(lease.held)
        self.assertEqual(fake.verbs, ["acquire", "release"])
        argv = fake.acquire_argv
        self.assertEqual(argv[1], self.adapter)
        self.assertEqual(argv[2], "acquire")
        self.assertEqual(argv[argv.index("--project") + 1], self.tmp)
        self.assertEqual(argv[argv.index("--pid") + 1], str(os.getpid()))
        self.assertEqual(argv[argv.index("--wait") + 1], str(A.SLOT_WAIT))
        self.assertEqual(argv[argv.index("--dir") + 1], self.tmp)
        self.assertEqual(fake.release_argv[2], "release")

    def test_custom_wait_and_pid_are_forwarded(self):
        fake = self.install()
        self.lease(wait=5, pid=4242).acquire()
        argv = fake.acquire_argv
        self.assertEqual(argv[argv.index("--wait") + 1], "5")
        self.assertEqual(argv[argv.index("--pid") + 1], "4242")

    def test_context_manager_releases_on_exception(self):
        fake = self.install()
        with self.assertRaises(ValueError):
            with self.lease() as lease:
                self.assertTrue(lease.held)
                raise ValueError("probe died mid-batch")
        self.assertEqual(fake.verbs, ["acquire", "release"])

    def test_refusal_raises_instead_of_running_unleased(self):
        fake = self.install(acquire_rc=75)
        with self.assertRaises(A.SlotRefused):
            self.lease().acquire()
        self.assertEqual(fake.verbs, ["acquire"])

    def test_broken_adapter_raises_not_passes(self):
        fake = self.install(acquire_rc=1)
        with self.assertRaises(A.SlotRefused):
            self.lease().acquire()
        self.assertEqual(fake.verbs, ["acquire"])

    def test_disabled_table_is_admitted_but_not_held(self):
        fake = self.install(acquire_out=FakeSubprocess.DISABLED)
        lease = self.lease()
        lease.acquire()
        self.assertFalse(lease.held)
        lease.release()
        self.assertEqual(fake.verbs, ["acquire"])
        self.assertIn("slot=-1", lease.note)

    def test_parent_lease_is_passed_through(self):
        fake = self.install()
        os.environ[A.SLOT_HELD_ENV] = "1"
        self.addCleanup(os.environ.pop, A.SLOT_HELD_ENV, None)
        lease = self.lease()
        lease.acquire()
        self.assertFalse(lease.held)
        self.assertIn("parent", lease.note)
        lease.release()
        self.assertEqual(fake.verbs, [])

    def test_absent_adapter_is_announced_not_silenced(self):
        fake = self.install()
        lease = self.lease(script=os.path.join(self.tmp, "no-slot.py"))
        lease.acquire()
        self.assertFalse(lease.held)
        self.assertIn("wall clock", lease.note)
        self.assertEqual(fake.verbs, [])

    def test_switch_off_is_announced(self):
        fake = self.install()
        lease = self.lease(enabled=False)
        lease.acquire()
        self.assertFalse(lease.held)
        self.assertIn("--no-slot", lease.note)
        self.assertEqual(fake.verbs, [])

    def test_kill_switch_closes_the_default_adapter_only(self):
        # ECONOMY_AUDIT_NO_SLOT is set for the whole suite, so a plain
        # BuildSlot must never queue behind the host's real slot table...
        self.assertFalse(self.lease(script=None).enabled)
        # ...while a caller that names its adapter explicitly still leases.
        self.assertTrue(self.lease().enabled)


class ProbeBatchCommand(SubprocessPatched):

    def split_guard(self, argv):
        """(wall seconds, the lake argv), or (None, argv) if unguarded."""
        guard = A._timeout_wrapper()
        if guard and argv[:1] == guard:
            return argv[1], argv[2:]
        return None, argv

    def test_command_is_the_lakefile_lean_options(self):
        fake = self.install(acquire_out=FakeSubprocess.DISABLED)
        self.audit(["Economy.a", "Economy.b"])
        self.assertEqual(len(fake.probes), 1)
        _secs, lake_argv = self.split_guard(fake.probes[0])
        self.assertEqual(lake_argv[0], self.lake)
        self.assertEqual(lake_argv[1:3], ["-d", self.tmp])
        self.assertEqual(lake_argv[3:5], ["env", "lean"])
        self.assertIn("autoImplicit=false", lake_argv)
        self.assertTrue(lake_argv[-1].endswith(".lean"))

    def test_wall_guard_is_always_in_front(self):
        fake = self.install(acquire_out=FakeSubprocess.DISABLED)
        self.audit()
        if not A._timeout_wrapper():
            self.skipTest("no timeout(1) on this host")
        self.assertEqual(fake.probes[0][0], A._timeout_wrapper()[0])

    def test_unleased_batch_gets_the_estate_bound(self):
        fake = self.install()
        self.audit(use_slot=False)
        self.assertEqual(A.PROBE_UNLEASED_S, 120)
        secs, _argv = self.split_guard(fake.probes[0])
        if secs is None:
            self.skipTest("no timeout(1) on this host")
        self.assertEqual(secs, str(A.PROBE_UNLEASED_S))
        self.assertEqual(fake.verbs, [])

    def test_leased_batch_gets_the_longer_bound(self):
        fake = self.install()
        self.audit()
        secs, _argv = self.split_guard(fake.probes[0])
        if secs is None:
            self.skipTest("no timeout(1) on this host")
        self.assertEqual(secs, str(A.PROBE_LEASED_S))

    def test_explicit_timeout_beats_both_defaults(self):
        fake = self.install()
        self.audit(timeout=7)
        secs, _argv = self.split_guard(fake.probes[0])
        if secs is None:
            self.skipTest("no timeout(1) on this host")
        self.assertEqual(secs, "7")

    def test_one_lease_per_batch_not_one_per_audit(self):
        fake = self.install()
        found, _u, _e, _n = self.audit(
            ["Economy.a", "Economy.b", "Economy.c"], batch=2)
        self.assertEqual(len(fake.probes), 2)
        self.assertEqual(fake.verbs,
                         ["acquire", "release", "acquire", "release"])
        self.assertEqual(sorted(found), ["Economy.a", "Economy.b", "Economy.c"])

    def test_refused_lease_never_reaches_the_compiler(self):
        fake = self.install(acquire_rc=75)
        with self.assertRaises(A.SlotRefused):
            self.audit(["Economy.a", "Economy.b"], batch=1)
        self.assertEqual(fake.probes, [])

    def test_a_walled_batch_is_an_error_not_a_pass(self):
        fake = self.install(probe_rc=124)
        _f, _u, errors, _n = self.audit()
        self.assertEqual(len(fake.probes), 1)
        self.assertTrue(any("wall bound" in e for e in errors), errors)

    def test_answers_are_read_from_the_kernel(self):
        self.install()
        found, unknown, errors, notes = self.audit(["Economy.a"])
        self.assertEqual(found, {"Economy.a": ["propext", "Classical.choice",
                                               "Quot.sound"]})
        self.assertEqual((unknown, errors, notes), ([], [], []))


class WalledBatches(SubprocessPatched):
    """A wall bound is a host condition, never a verdict about the corpus.

    Measured 2026-11-14: with this repository's own CI kernel leg running the
    same pass on the same host, probe batch 3 of 80 declarations passed its 300s
    bound (rc=124, whole pass 842.20s). The gate then published 81 violations
    reading like an unsound corpus, and MATH.json demotions are keyed on exactly
    that shape. These cases pin the two halves of the cure: a walled batch is
    split and retried, and what is still unanswered exits EX_TEMPFAIL as
    unverified.
    """

    def test_a_walled_batch_is_split_and_retried(self):
        fake = self.install(wall_above=2)
        status = {}
        names = ["Economy.a", "Economy.b", "Economy.c", "Economy.d"]
        found, _u, errors, _n = self.audit(names, batch=4, status=status)
        self.assertEqual(sorted(found), sorted(names))
        self.assertEqual(errors, [])
        self.assertEqual(status["lost"], [])
        self.assertEqual(status["splits"], 1)
        # 4 walled, then the two halves of 2 each answered
        self.assertEqual(len(fake.probes), 3)

    def test_the_retried_halves_carry_the_same_declarations(self):
        fake = self.install(wall_above=1)
        status = {}
        names = ["Economy.a", "Economy.b", "Economy.c", "Economy.d"]
        found, _u, _e, _n = self.audit(names, batch=4, status=status)
        self.assertEqual(sorted(found), sorted(names))
        sizes = []
        for argv in fake.probes:
            with open(argv[-1], encoding="utf-8") as fh:
                body = fh.read()
            sizes.append(len([n for n in names if n in body]))
        sizes = []
        for argv in fake.probes:
            with open(argv[-1], encoding="utf-8") as fh:
                body = fh.read()
            sizes.append(len([n for n in names if n in body]))
        # One batch of 4 walled, then the two halves of 2 — each of which walled
        # too and was retried as singles. Seven compiler runs, all four answers.
        self.assertEqual(sorted(sizes), [1, 1, 1, 1, 2, 2, 4])
        self.assertEqual(status["splits"], 3)
        self.assertEqual(status["lost"], [])
        # A split is retried before its sibling is attempted, so the first answer
        # comes back from a small chunk on a host that is slow rather than wedged.
        self.assertEqual(sizes[0], 4)
        self.assertEqual(sizes[1], 2)
        self.assertEqual(sizes[2], 1)

    def test_splitting_stops_at_one_declaration(self):
        fake = self.install(probe_rc=124)
        status = {}
        found, _u, errors, _n = self.audit(["Economy.a"], batch=1, status=status)
        self.assertEqual(found, {})
        self.assertEqual(status["lost"], ["Economy.a"])
        self.assertEqual(status["splits"], 0)
        self.assertEqual(len(fake.probes), 1)
        self.assertTrue(errors[0].startswith(A.WALL_TAG), errors)
        self.assertIn("wall bound", errors[0])

    def test_a_deep_split_terminates_and_names_every_declaration_once(self):
        fake = self.install(probe_rc=124)
        status = {}
        names = ["Economy.n%d" % i for i in range(8)]
        found, _u, errors, _n = self.audit(names, batch=8, status=status)
        self.assertEqual(found, {})
        self.assertEqual(sorted(status["lost"]), sorted(names))
        # 8, then 4+4, then four pairs, then eight singles: 1+2+4+8
        self.assertEqual(len(fake.probes), 15)
        self.assertEqual(status["splits"], 7)
        self.assertEqual(len(errors), 8)
        self.assertEqual(len(status["walls"]), 15)

    def test_each_attempt_takes_and_releases_its_own_lease(self):
        fake = self.install(wall_above=1)
        self.audit(["Economy.a", "Economy.b"], batch=2, status={})
        self.assertEqual(fake.verbs, ["acquire", "release"] * len(fake.probes))

    def test_a_wall_never_becomes_a_soundness_violation(self):
        names = ["Economy.a", "Economy.b"]
        c = _census_of(names)
        found, unknown, notes = {}, [], []
        errors = [A.WALL_TAG + "probe batch #1 hit its 300s wall bound (rc=124)"]
        v = A.kernel_violations(c, found, unknown, errors, notes, lost=names)
        self.assertEqual(v, [], "a host that was too slow must not indict theorems")
        # Without the lost set the same pass DOES report the declarations as
        # unanswered, which is the shape the fix removes: two findings claiming
        # the kernel was never consulted are the gate's failure, not the corpus's.
        without = A.kernel_violations(c, found, unknown, errors, notes)
        self.assertEqual(len(without), 2, without)
        self.assertTrue(all(A.WALL_TAG not in x for x in without), without)
        self.assertTrue(any("no `#print axioms` answer" in x for x in without),
                        without)

    def test_answers_outside_the_allowed_set_are_still_violations(self):
        names = ["Economy.a"]
        c = _census_of(names)
        v = A.kernel_violations(c, {"Economy.a": ["sorryAx"]}, [], [], [],
                                lost=[])
        self.assertEqual(len(v), 1, v)
        self.assertIn("sorryAx", v[0])


class KernelIncompleteVerdict(SubprocessPatched):
    """The gate's third outcome: it ran, and it does not know."""

    def install_wall(self, lost):
        real = A.run_kernel_audit

        def fake_audit(root, names, **kw):
            st = kw.get("status")
            if st is not None:
                st["lost"] = list(lost)
                st["walls"] = ["probe batch #1 hit its 300s wall bound (rc=124)"]
                st["splits"] = 2
            return ({nm: list(A.ALLOWED_AXIOMS) for nm in names if nm not in lost},
                    [], [A.WALL_TAG + "probe batch #1 hit its 300s wall bound"], [])

        A.run_kernel_audit = fake_audit
        self.addCleanup(setattr, A, "run_kernel_audit", real)

    def test_evaluate_exits_tempfail_when_the_kernel_was_not_asked(self):
        c = A.census(REPO_ROOT)
        lost = [c["public_kernel"][0].full]
        self.install_wall(lost)
        rc, _c, report = A.evaluate(REPO_ROOT, verify_kernel=True,
                                   skip_readme=True, skip_ci=True)
        self.assertEqual(rc, A.EX_TEMPFAIL, report["violations"])
        self.assertEqual(report["rc"], A.EX_TEMPFAIL)
        self.assertEqual(report["violations"], [],
                         "unverified declarations are not findings about them")
        self.assertEqual(report["kernel_lost"], lost)
        self.assertEqual(report["kernel_splits"], 2)

    def test_a_real_violation_outranks_the_retry_signal(self):
        real = A.run_kernel_audit

        def fake_audit(root, names, **kw):
            st = kw.get("status")
            if st is not None:
                st["lost"] = []
            return ({nm: ["sorryAx"] for nm in names}, [], [], [])

        A.run_kernel_audit = fake_audit
        self.addCleanup(setattr, A, "run_kernel_audit", real)
        rc, _c, report = A.evaluate(REPO_ROOT, verify_kernel=True,
                                    skip_readme=True, skip_ci=True)
        self.assertEqual(rc, 1, report["violations"][:3])

    def test_the_json_never_calls_an_incomplete_pass_clean(self):
        c = A.census(REPO_ROOT)
        lost = [c["public_kernel"][0].full]
        self.install_wall(lost)
        _rc, _c, report = A.evaluate(REPO_ROOT, verify_kernel=True,
                                     skip_readme=True, skip_ci=True)
        out = os.path.join(self.tmp, "incomplete.json")
        A.emit_json(out, REPO_ROOT, c, report)
        with open(out, encoding="utf-8") as fh:
            d = json.load(fh)
        self.assertFalse(d["clean"], "an unfinished kernel pass is not a clean one")
        self.assertTrue(d["kernel_incomplete"])
        self.assertEqual(d["kernel_unverified_declarations"], lost)
        self.assertEqual(d["exit_code"], A.EX_TEMPFAIL)
        self.assertEqual(d["violations"], [])

    def test_the_cli_says_incomplete_rather_than_clean(self):
        import contextlib
        import io
        c = A.census(REPO_ROOT)
        self.install_wall([c["public_kernel"][0].full])
        buf = io.StringIO()
        with contextlib.redirect_stdout(buf):
            rc = A.main(["--root", REPO_ROOT, "--check", "--verify-kernel",
                         "--skip-readme", "--skip-ci", "--quiet"])
        out = buf.getvalue()
        self.assertEqual(rc, A.EX_TEMPFAIL)
        self.assertIn("INCOMPLETE", out)
        self.assertNotIn("CLEAN", out)
        self.assertIn("NO soundness verdict", out)


def _census_of(names):
    """A census-shaped dict for kernel_violations, with no corpus involved."""
    return {"public_kernel": [_Decl(n) for n in names]}


class _Decl(object):
    def __init__(self, full):
        self.full = full


class HardeningLexicalAndDeclScan(unittest.TestCase):
    """Pin Lean 4 lexical masking, modifiers, attributes, scopes, and `_root_.`."""

    def test_doc_comment_openers_do_not_self_close(self):
        # Lean 4 `/--` and `/-!` consume 3 chars before nested comment scanning,
        # so `/--/` and `/-!/` stay open until a matching `-/`.
        for opener in ("/--/", "/-!/"):
            src = "%s sorry -/\ntheorem ok : True := trivial\n" % opener
            stripped = A.strip_comments(src)
            self.assertEqual(len(stripped), len(src))
            scan, _ = A.scan_source("T.lean", src)
            self.assertEqual(scan.sorry, [], opener)

        # `/---/` consumes `/--` (3 chars) then closes on `-/` (chars 3..4).
        src_close = "/---/ sorry\n"
        scan, _ = A.scan_source("T.lean", src_close)
        self.assertEqual(scan.sorry, [1])

        # Inside an already-open block comment, `/-` and `-/` consume 2 chars.
        src_nested = "/- /--/ -/ sorry\n"
        scan, _ = A.scan_source("T.lean", src_nested)
        self.assertEqual(scan.sorry, [1])

    def test_raw_strings_r_hash_and_legacy_hash_are_masked(self):
        clean_src = (
            'def a := r#"sorry "quoted" native_decide"#\n'
            'def b := r##"contains "# and sorry"##\n'
            'def c := r"sorry"\n'
            'def d := #"sorry"#\n'
            'def e := #[[sorry]]#\n'
        )
        stripped = A.strip_comments(clean_src)
        self.assertEqual(len(stripped), len(clean_src))
        self.assertEqual(stripped.count("\n"), clean_src.count("\n"))
        scan, _ = A.scan_source("T.lean", clean_src)
        self.assertEqual((scan.sorry, scan.native_decide), ([], []))

        # Raw strings have no backslash escapes: `\"#` closes `r#"...`.
        escaped_close = 'def a := r#"x\\"#\ntheorem bad : P := by sorry\n'
        scan, _ = A.scan_source("T.lean", escaped_close)
        self.assertEqual(scan.sorry, [2])

        escaped_close_plain = 'def a := r"x\\" sorry\n'
        scan, _ = A.scan_source("T.lean", escaped_close_plain)
        self.assertEqual(scan.sorry, [1])

        # `r` preceded by an identifier character is not a raw-string prefix.
        ident_r = 'def bar := foo_r#"ok"# + sorry\n'
        scan, _ = A.scan_source("T.lean", ident_r)
        self.assertEqual(scan.sorry, [1])

    def test_interpolated_string_holes_stay_live_and_literals_masked(self):
        # Literal segments stay masked; `{...}` holes stay live.
        clean = (
            'def a := s!"sorry {1 + 1} native_decide"\n'
            'def b := s!"escaped \\{sorry}"\n'
            'def c := panic! "prose {sorry}"\n'
        )
        scan, _ = A.scan_source("T.lean", clean)
        self.assertEqual((scan.sorry, scan.native_decide), ([], []))

        for case in (
            'def a := s!"val={sorry}"\n',
            'def b := m!"val={native_decide}"\n',
            'def c := f! "val={sorry}"\n',
            'def d := s!"outer {s!"inner {sorry}"}"\n',
            'def e := s!"bs \\\\{sorry}"\n',
            'def f := s!"cmt {/- } -/ sorry}"\n',
            'def g := s!"str {"}" ++ sorry}"\n',
            'def h := s!"raw {r#"}"# ++ sorry}"\n',
            "def k := s!\"chr {'}' ++ sorry}\"\n",
            'def m := s!"rec {({ a := sorry } : S).a}"\n',
            'def u := s!"unclosed {sorry\ndef v := "later"\n',
        ):
            scan, _ = A.scan_source("T.lean", case)
            self.assertTrue(scan.sorry or scan.native_decide, case)

    def test_identifier_primes_never_mask_live_code(self):
        # Two primed identifiers on the same line previously opened a fake char
        # literal spanning everything between the apostrophes.
        src = (
            "namespace Economy\n"
            "theorem foo' (h1' h2' : P) : Q := by\n"
            "  exact (h1'.add sorry).add (h2'.mul 1)\n"
            "theorem bar'' (x'' : Nat) : x'' = x'' := by sorry\n"
            "def c1 := 'a'\n"
            "def c2 := '\\n'\n"
            "def c3 := '\\''\n"
            "def c4 := '\\x41'\n"
            "def c5 := '\\u03B1'\n"
            "end Economy\n"
        )
        stripped = A.strip_comments(src)
        self.assertEqual(len(stripped), len(src))
        scan, _ = A.scan_source("Economy/Primes.lean", src)
        self.assertEqual(scan.sorry, [3, 4])
        names = {d.full for d in scan.decls}
        self.assertIn("Economy.foo'", names)
        self.assertIn("Economy.bar''", names)
        self.assertNotIn("'a'", stripped)
        self.assertNotIn("'\\u03B1'", stripped)

    def test_root_qualified_bans_and_decide_plus_native_caught(self):
        src = (
            "theorem a : P := by _root_.sorry\n"
            "theorem b : P := _root_.sorryAx P false\n"
            "theorem c : P := by _root_.native_decide\n"
            "theorem d : P := by decide +native\n"
            "theorem e : P := by decide +revert +native\n"
        )
        scan, _ = A.scan_source("T.lean", src)
        self.assertEqual(scan.sorry, [1])
        self.assertEqual(scan.sorryax, [2])
        self.assertEqual(scan.native_decide, [3, 4, 5])

    def test_attributed_public_and_multiline_decls_caught(self):
        src = (
            "@[inline] axiom bad1 : False\n"
            "@[simp,\n"
            "  inline]\n"
            "axiom bad2 : False\n"
            "@[simp] theorem fake1 : P := True\n"
            "public theorem fake2 : P := trivial\n"
            "theorem fake3\n"
            "    (x : Nat) : P := True\n"
            "theorem fake4\n"
            "    (x : Nat) : P :=\n"
            "  PUnit\n"
            "theorem ok_default (h : Prop := True) : Q := by exact rfl\n"
            '@[inline, extern "c_fn"] opaque ext1 : Nat\n'
            '@[implemented_by foo] def ext2 : Nat := 0\n'
        )
        scan, _ = A.scan_source("T.lean", src)
        self.assertEqual([nm for nm, _ in scan.axioms], ["bad1", "bad2"])
        self.assertEqual(scan.placeholders, [5, 6, 8, 11])
        self.assertEqual(scan.extern, 2)

    def test_root_decl_name_and_unified_scope_stack(self):
        src = (
            "namespace Economy.Sub\n"
            "noncomputable section\n"
            "theorem inside_anon : P := by rfl\n"
            "end\n"
            "section Helper\n"
            "theorem inside_helper : P := by rfl\n"
            "end Helper\n"
            "theorem after_helper : P := by rfl\n"
            "theorem _root_.top_level_thm : P := by rfl\n"
            "end Unknown\n"
            "theorem still_in_sub : P := by rfl\n"
            "end Sub\n"
            "theorem back_in_economy : P := by rfl\n"
            "end Economy\n"
            "theorem at_root : P := by rfl\n"
        )
        scan, _ = A.scan_source("T.lean", src)
        fulls = {d.name: d.full for d in scan.decls}
        self.assertEqual(fulls["inside_anon"], "Economy.Sub.inside_anon")
        self.assertEqual(fulls["inside_helper"], "Economy.Sub.inside_helper")
        self.assertEqual(fulls["after_helper"], "Economy.Sub.after_helper")
        self.assertEqual(fulls["top_level_thm"], "top_level_thm")
        self.assertEqual(fulls["still_in_sub"], "Economy.Sub.still_in_sub")
        self.assertEqual(fulls["back_in_economy"], "Economy.back_in_economy")
        self.assertEqual(fulls["at_root"], "at_root")

    def test_primed_names_preserved_in_probe_parsing(self):
        out = (
            "'Economy.foo'' depends on axioms: [propext]\n"
            "Economy.bar' does not depend on any axioms\n"
            "error: unknown identifier 'Economy.missing''\n"
        )
        found, unknown, errors = A.parse_probe_output(out)
        self.assertEqual(found, {"Economy.foo'": ["propext"], "Economy.bar'": []})
        self.assertEqual(unknown, ["Economy.missing'"])
        self.assertEqual(errors, [])


class HardeningReadmeForecastAndWorkflow(Fixture):
    """Pin README census integrity, forecast table context, CI step parsing, and docs."""

    def test_multiple_print_axioms_and_primed_citations(self):
        text = (
            "#print axioms Economy.Sub.headline_result\n"
            "#print axioms Economy.Sub.no_such_second_thm\n"
            "also `Economy.Sub.foo'`\n"
        )
        cites = A.readme_citations(text)
        self.assertIn("Economy.Sub.headline_result", cites)
        self.assertIn("Economy.Sub.no_such_second_thm", cites)
        self.assertIn("Economy.Sub.foo'", cites)

    def test_malformed_census_blocks_refused_in_audit_and_write(self):
        c = self.census()
        # Inverted markers (`end` before `begin`)
        inverted = "# %s\ntheorem_count: 2\n# %s\n" % (A.CENSUS_END, A.CENSUS_BEGIN)
        self.assertIsNone(A.parse_census_block(inverted))
        v = A.readme_violations(self.root, c, readme_text=inverted)
        self.assertTrue(any("malformed" in x and "before" in x for x in v), v)
        write(os.path.join(self.root, "README.md"), inverted)
        with self.assertRaises(SystemExit):
            A.write_census_block(self.root)
        # README must remain untouched when write_census_block refuses
        self.assertEqual(A.read_text(os.path.join(self.root, "README.md")), inverted)

        # Duplicate census blocks
        dup_blocks = self.readme + "\n# %s\n# %s\n" % (A.CENSUS_BEGIN, A.CENSUS_END)
        self.assertIsNone(A.parse_census_block(dup_blocks))
        v = A.readme_violations(self.root, c, readme_text=dup_blocks)
        self.assertTrue(any("malformed" in x and "exactly one" in x for x in v), v)
        write(os.path.join(self.root, "README.md"), dup_blocks)
        with self.assertRaises(SystemExit):
            A.write_census_block(self.root)

        # Duplicate key and unparseable non-comment line inside a census block
        dup_key = self.readme.replace(
            "theorem_count: 2", "theorem_count: 2\ntheorem_count: 99\nnot_a_kv_line"
        )
        v = A.readme_violations(self.root, c, readme_text=dup_key)
        self.assertTrue(any("duplicate key `theorem_count`" in x for x in v), v)
        self.assertTrue(any("malformed line" in x for x in v), v)

    def test_forecast_same_line_bullet_boundary_suffix_and_unnumbered(self):
        c = self.census()
        # Same-line second broken citation must not be masked by the first valid one
        same_line = (
            "`second_result` (`Economy/Bar.lean:3`) and "
            "`no_such_thm` (`Economy/Bar.lean:3`)\n"
        )
        v = A.forecast_violations(self.root, c, md_text=same_line)
        self.assertEqual(len(v), 1, v)
        self.assertIn("no_such_thm", v[0])

        # New bullet without a declaration token must not inherit the prior bullet's token
        bullets = "- `second_result` is proved\n- (`Economy/Bar.lean:3`)\n"
        v = A.forecast_violations(self.root, c, md_text=bullets)
        self.assertEqual(len(v), 1, v)
        self.assertIn("no named declaration", v[0])

        # Partial namespace suffix & unnumbered file citations
        ok_md = (
            "- `Sub.headline_result` — `Economy/Foo.lean:5`\n"
            "- `Sub.headline_result` — `Economy/Foo.lean` (bridge)\n"
        )
        self.assertEqual(A.forecast_violations(self.root, c, md_text=ok_md), [])

        bad_unnumbered = "- `second_result` — `Economy/Foo.lean` (wrong file)\n"
        v = A.forecast_violations(self.root, c, md_text=bad_unnumbered)
        self.assertEqual(len(v), 1, v)
        self.assertIn("Economy/Bar.lean:3", v[0])

    def test_ci_step_parsing_run_scalars_and_bypass_forms(self):
        # Bare `- run:` gate step without step-level timeout is caught
        bare_no_timeout = good_ci() + "      - run: lake build Economy\n"
        v = A.ci_violations(self.root, text=bare_no_timeout)
        self.assertTrue(any("step-level timeout-minutes" in x for x in v), v)

        # Bare `- run:` with unguarded `lake exe cache get` is caught even right
        # after a warm_cache.py step (must not merge into previous step!)
        bare_cache = good_ci() + (
            "      - name: Warm\n"
            "        timeout-minutes: 5\n"
            "        run: python3 scripts/warm_cache.py --apply\n"
            "      - run: lake exe cache get\n"
            "        timeout-minutes: 5\n"
        )
        v = A.ci_violations(self.root, text=bare_cache)
        self.assertTrue(any("symlink preflight" in x for x in v), v)

        # Guard word only in `- name:` (not in `run:`) does not guard `lake exe cache get`
        name_only_guard = good_ci() + (
            "      - name: Seed via scripts/warm_cache.py\n"
            "        timeout-minutes: 5\n"
            "        run: lake exe cache get\n"
        )
        v = A.ci_violations(self.root, text=name_only_guard)
        self.assertTrue(any("symlink preflight" in x for x in v), v)

        # `run: |-` and blank lines inside `run: |` without `set -euo pipefail`
        chomped_missing_pipefail = good_ci().replace(
            "        run: |\n          set -euo pipefail\n",
            "        run: |-\n          echo start\n\n",
        )
        v = A.ci_violations(self.root, text=chomped_missing_pipefail)
        self.assertTrue(any("set -euo pipefail" in x for x in v), v)

        # Backticks inside single-line `run:` double-quoted string
        single_bt = good_ci() + (
            '      - run: echo "Skipping `lake exe cache get`" && lake build Economy\n'
            "        timeout-minutes: 5\n"
        )
        v = A.ci_violations(self.root, text=single_bt)
        self.assertTrue(any("execute as a command" in x for x in v), v)

        # Second job checkout missing `persist-credentials: false`
        second_checkout = good_ci() + (
            "  extra:\n"
            "    runs-on: [self-hosted, lean]\n"
            "    timeout-minutes: 10\n"
            "    steps:\n"
            "      - uses: actions/checkout@v4\n"
            "        with:\n"
            "          clean: false\n"
        )
        v = A.ci_violations(self.root, text=second_checkout)
        self.assertTrue(any("persist credentials" in x for x in v), v)

        # `timeout-minutes: 0`, `continue-on-error: True`, `|| :`, `rm -fr`
        zero_to = good_ci().replace("timeout-minutes: 30", "timeout-minutes: 0")
        self.assertTrue(any("step-level timeout-minutes" in x for x in A.ci_violations(self.root, text=zero_to)))

        upper_coe = good_ci().replace("      - name: Build and gate",
                                      "      - name: Build and gate\n        continue-on-error: True")
        self.assertTrue(any("continue-on-error" in x for x in A.ci_violations(self.root, text=upper_coe)))

        or_colon = good_ci().replace("--verify-kernel", "--verify-kernel || :")
        self.assertTrue(any("|| :" in x for x in A.ci_violations(self.root, text=or_colon)))

        rm_fr = good_ci().replace("          python3 scripts",
                                  "          rm -fr .lake/packages\n          python3 scripts")
        self.assertTrue(any("destructive cache command" in x for x in A.ci_violations(self.root, text=rm_fr)))

        # Gate tokens appearing only in `- name:` (not in `run:`) are rejected
        fake_name_gate = (
            "name: CI\njobs:\n  a:\n    runs-on: [self-hosted, lean]\n"
            "    timeout-minutes: 10\n    steps:\n"
            "      - uses: actions/checkout@v4\n        with:\n"
            "          persist-credentials: false\n          clean: false\n"
            "      - name: audit_axioms.py --check --verify-kernel --no-slot\n"
            "        timeout-minutes: 5\n        run: echo ok\n"
        )
        v = A.ci_violations(self.root, text=fake_name_gate)
        self.assertTrue(any("audit_axioms.py" in x for x in v), v)

    def test_split_markdown_lake_make_guide_and_emit_json(self):
        # CommonMark fence matching: 4-backtick fence not closed by 3 backticks or ~~~
        md = "````markdown\n```bash\n~~~\n````\nafter\n"
        prose, cmds = A.split_markdown(md)
        self.assertEqual([n for n, _ in prose], [5])
        self.assertEqual(len(cmds), 4)

        # lake_targets: comments, single quotes, multi-line defaultTargets, invalid TOML
        toml = (
            "# comment\n"
            "defaultTargets = [\n"
            "  'Economy', # inline comment\n"
            "]\n"
            "[[lean_exe]]\n"
            "name = 'Tool' # trailing\n"
        )
        write(os.path.join(self.root, "lakefile.toml"), toml)
        names, why = A.lake_targets(self.root)
        self.assertEqual((names, why), ({"Economy", "Tool"}, ""))
        self.assertEqual(A._lake_targets_from_text_regex(toml), {"Economy", "Tool"})

        write(os.path.join(self.root, "lakefile.toml"), "defaultTargets = [unclosed\n")
        names, why = A.lake_targets(self.root)
        self.assertIsNone(names)
        self.assertIn("invalid TOML", why)

        # make_targets: strip `#` comments and parse multi-target rules
        write(
            os.path.join(self.root, "Makefile"),
            ".PHONY: proof census # comment_not_a_target\n"
            "VAR := ignored_var\n"
            "alpha beta: proof # rule comment\n"
            "\t@echo hi\n",
        )
        rules = A.make_targets(self.root)
        self.assertEqual(rules, {"proof", "census", "alpha", "beta"})

        # guide_violations catches removing only `Quot.sound` (not just `propext`)
        v = A.guide_violations(
            self.root,
            docs={"CLAUDE.md": GUIDE.replace(", Quot.sound", "")},
        )
        self.assertTrue(any("Quot.sound" in x for x in v), v)

        # emit_json creates missing parent directories
        c = self.census()
        _, _, report = A.evaluate(self.root, skip_guide=True)
        nested = os.path.join(self.root, "nested", "sub", "report.json")
        A.emit_json(nested, self.root, c, report)
        self.assertTrue(os.path.isfile(nested))


class HardeningMaskingEnvAndFailClosed(SubprocessPatched):
    """Pin guillemet identifiers, unclosed raw strings, multiline modifiers/decide,
    GIT_* env stripping, CLI bounds, and symlink-safe atomic writes."""

    def test_guillemet_escaped_identifiers_never_swallow_code(self):
        src = (
            'def «foo--bar» := sorry\n'
            'def «foo/-bar» := sorry\n'
            'def «foo"bar» := sorry\n'
            "def «foo'bar» := sorry\n"
            'def «interp» := s!"x={«a}b» + sorry}"\n'
        )
        stripped = A.strip_comments(src)
        self.assertEqual(len(stripped), len(src))
        scan, _ = A.scan_source("T.lean", src)
        self.assertEqual(scan.sorry, [1, 2, 3, 4, 5])

    def test_unclosed_raw_strings_fail_closed_without_swallowing_code(self):
        for case in (
            'def a := r#"unclosed\ntheorem bad : P := by sorry\n',
            'def b := #"unclosed\ntheorem bad : P := by sorry\n',
            'def c := #[[unclosed\ntheorem bad : P := by sorry\n',
            'def d := r"unclosed\ntheorem bad : P := by sorry\n',
        ):
            scan, _ = A.scan_source("T.lean", case)
            self.assertEqual(scan.sorry, [2], case)

    def test_standalone_modifiers_and_multiline_decide_plus_native(self):
        src = (
            "namespace Economy\n"
            "private\n"
            "theorem hidden_a : P := by rfl\n"
            "private @[inline]\n"
            "theorem hidden_b : P := by rfl\n"
            "theorem bad_nd1 : P := by\n"
            "  decide\n"
            "    +native\n"
            "theorem bad_nd2 : P := by\n"
            "  _root_.decide +revert\n"
            "    +native\n"
            "end Economy\n"
        )
        scan, _ = A.scan_source("Economy/Mod.lean", src)
        by_name = {d.name: d for d in scan.decls}
        self.assertTrue(by_name["hidden_a"].private)
        self.assertTrue(by_name["hidden_b"].private)
        self.assertEqual(scan.native_decide, [7, 10])

    def test_subprocess_env_strips_git_overrides(self):
        seen_envs = []
        fake = self.install()
        real_run = fake.run

        def spy_run(argv, **kw):
            seen_envs.append((argv, kw.get("env")))
            return real_run(argv, **kw)

        fake.run = spy_run
        old = {k: os.environ.get(k) for k in ("GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE")}
        os.environ["GIT_DIR"] = "/tmp/foreign-git"
        os.environ["GIT_WORK_TREE"] = "/tmp/foreign-wt"
        os.environ["GIT_INDEX_FILE"] = "/tmp/foreign-idx"
        try:
            self.audit(["Economy.a"])
        finally:
            for k, v in old.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v

        self.assertGreaterEqual(len(seen_envs), 3)  # acquire, probe, release
        for argv, env in seen_envs:
            self.assertIsInstance(env, dict, argv)
            self.assertFalse(
                any(k.startswith("GIT_") for k in env),
                (argv, [k for k in env if k.startswith("GIT_")]),
            )

    def test_kernel_signal_exit_is_walled_and_nonzero_partial_leaves_note(self):
        # Negative return code (signal kill) must be treated as a wall bound
        fake_sig = self.install(probe_rc=-9)
        status = {}
        _f, _u, errors, _n = self.audit(["Economy.a"], batch=1, status=status)
        self.assertEqual(status["lost"], ["Economy.a"])
        self.assertTrue(any(e.startswith(A.WALL_TAG) for e in errors), errors)
        self.assertEqual(len(fake_sig.probes), 1)

        # Non-zero exit even when an axiom line was printed must record a note
        self.install(probe_rc=1)
        found, unknown, errors, notes = self.audit(["Economy.a"], batch=1)
        self.assertIn("Economy.a", found)
        self.assertEqual((unknown, errors), ([], []))
        self.assertTrue(any("exited rc=1" in n for n in notes), notes)

    def test_invalid_numeric_bounds_and_cli_fail_closed(self):
        for bad_batch in (0, -1, True):
            with self.assertRaises(RuntimeError):
                A.run_kernel_audit(self.tmp, ["Economy.a"], batch=bad_batch, lake=self.lake)
        for bad_timeout in (0, -5, False):
            with self.assertRaises(RuntimeError):
                A.run_kernel_audit(self.tmp, ["Economy.a"], timeout=bad_timeout, lake=self.lake)
        for bad_wait in (-1, True):
            with self.assertRaises(A.SlotRefused):
                A.BuildSlot(self.tmp, wait=bad_wait, enabled=False)

        for bad_argv in (
            ["--root", REPO_ROOT, "--check", "--batch", "0"],
            ["--root", REPO_ROOT, "--check", "--timeout", "0"],
            ["--root", REPO_ROOT, "--check", "--slot-wait", "-1"],
            ["--root", os.path.join(self.tmp, "does-not-exist"), "--check"],
            ["--root", REPO_ROOT, "--check", "--json", ""],
        ):
            self.assertEqual(A.main(bad_argv), 2, bad_argv)

    def test_atomic_writes_refuse_symlinks(self):
        victim = write(os.path.join(self.tmp, "victim.txt"), "untouched\n")
        sym_json = os.path.join(self.tmp, "out.json")
        os.symlink(victim, sym_json)

        c = A.census(REPO_ROOT)
        _, _, report = A.evaluate(REPO_ROOT, skip_guide=True)
        with self.assertRaises(OSError):
            A.emit_json(sym_json, REPO_ROOT, c, report)
        self.assertEqual(
            A.main(["--root", REPO_ROOT, "--check", "--quiet", "--json", sym_json]),
            2,
        )

        # write_census_block must also refuse a symlinked README.md
        mini = os.path.join(self.tmp, "mini-repo")
        write(
            os.path.join(mini, "Economy", "A.lean"),
            "namespace Economy\ntheorem t : True := by trivial\nend Economy\n",
        )
        os.symlink(victim, os.path.join(mini, "README.md"))
        with self.assertRaises(SystemExit):
            A.write_census_block(mini)
        self.assertEqual(A.read_text(victim), "untouched\n")


if __name__ == "__main__":
    unittest.main(verbosity=2)
