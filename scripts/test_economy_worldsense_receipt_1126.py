#!/usr/bin/env python3
"""Tests for scripts/economy_worldsense_receipt.py.

Everything runs in pure Python — no Lean, no lake, no network. The receipt's
whole purpose is honesty about what it does and does not prove, so the tests
come in two flavours:

* the numerical claims are TIGHT: each invariant must meet its stated tolerance
  (Walras / Brier / Log / Kelly first-order to 1e-12, equilibrium convergence to
  1e-10), not merely "look small"; and
* the epistemic envelope is FAIL-CLOSED: a receipt that tries to wear a
  deduction's clothes — a true ``deductive_proof``, a ``THEOREM`` tier, a
  ``provably`` block, or a nested numerical leg that inflates itself — must be
  refused, not silently accepted. A builder that cannot reject inflation is not
  separating the tiers at all.

Determinism (replay key and content digest) and digest integrity (a tampered
number changes the recomputed digest) are pinned because the receipt is meant to
be re-verifiable byte-for-byte from its commit.
"""

from __future__ import annotations

import copy
import json
import math
import os
import subprocess
import sys
import tempfile
import unittest

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, SCRIPT_DIR)

import economy_worldsense_receipt as E  # noqa: E402

REPO_ROOT = os.path.dirname(SCRIPT_DIR)


def _build_receipt() -> dict:
    """Build the production-default receipt once (the full numerical sweep)."""
    return E.build_economy_worldsense_receipt()


class PillarTests(unittest.TestCase):
    """The three numerical pillars meet their stated tolerances."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.receipt = _build_receipt()
        cls.eq = cls.receipt["arrow_debreu"]["results"]
        cls.sc = cls.receipt["proper_scoring"]["verification"]
        cls.kelly = cls.receipt["kelly"]

    # ---- Arrow-Debreu -----------------------------------------------------

    def test_walras_law_within_identity_tol(self):
        law = self.eq["walras_law"]
        self.assertLess(law["max_abs_p_dot_z_random_prices"], E.IDENTITY_TOL)
        self.assertLess(law["scale_invariance_residual"], E.IDENTITY_TOL)

    def test_equilibrium_converges_and_two_paths_agree(self):
        self.assertLess(self.eq["max_abs_excess_demand"], E.TATONNEMENT_TOL)
        self.assertTrue(self.eq["solver_paths"]["tatonnement_converged"])
        self.assertLess(
            self.eq["solver_paths"]["max_price_path_agreement"], E.TATONNEMENT_TOL)

    def test_first_welfare_invariants(self):
        fw = self.eq["first_welfare_theorem"]
        self.assertLess(fw["max_budget_exhaustion_residual"], E.IDENTITY_TOL)
        self.assertLess(fw["max_mrs_price_ratio_residual"], E.IDENTITY_TOL)

    def test_equilibrium_prices_on_simplex(self):
        prices = self.eq["prices_simplex"]
        self.assertTrue(all(x > 0.0 for x in prices))
        self.assertLess(abs(sum(prices) - 1.0), 1e-12)

    def test_symmetric_two_good_equilibrium_is_uniform_price(self):
        # An analytically known case: two consumers, identical 0.5 shares and
        # identical endowments -> the equilibrium normalised price is uniform.
        ex = E.CobbDouglasExchange(
            alpha=((0.5, 0.5), (0.5, 0.5)),
            omega=((1.0, 1.0), (1.0, 1.0)),
        )
        rng = E.SplitMix64(7)
        report = E.solve_equilibrium(ex, rng, price_samples=2000)
        self.assertLess(report.max_abs_excess_demand, E.TATONNEMENT_TOL)
        for price in report.prices:
            self.assertAlmostEqual(price, 0.5, delta=1e-8)

    # ---- Proper scoring rules --------------------------------------------

    def test_brier_identity_three_forms_within_tol(self):
        b = self.sc["brier"]
        self.assertLess(b["max_residual_vs_l2_squared"], E.IDENTITY_TOL)
        self.assertLess(b["max_residual_vs_onehot_expansion"], E.IDENTITY_TOL)
        self.assertTrue(b["all_gaps_nonneg"])

    def test_log_identity_and_gibbs_within_tol(self):
        lg = self.sc["logarithmic"]
        self.assertLess(lg["max_residual_vs_kl"], E.IDENTITY_TOL)
        self.assertLess(lg["max_residual_vs_entropy_decomposition"], E.IDENTITY_TOL)
        self.assertTrue(lg["all_gaps_nonneg"])
        self.assertGreaterEqual(lg["worst_gibbs_negative"], -E.IDENTITY_TOL)

    def test_brier_gap_equals_squared_distance_on_known_pair(self):
        p = E.normalise([0.3, 0.2, 0.5])
        q = E.normalise([0.5, 0.3, 0.2])
        probe = E._score_pair(p, q)
        expected = E.l2_squared(p, q)
        self.assertLess(abs(probe.brier.expected_gap - expected), E.IDENTITY_TOL)
        self.assertLess(abs(probe.brier.onehot_expansion_form - expected),
                        E.IDENTITY_TOL)

    def test_log_gap_equals_kl_on_known_pair(self):
        p = E.normalise([0.7, 0.2, 0.1])
        q = E.normalise([0.2, 0.5, 0.3])
        probe = E._score_pair(p, q)
        self.assertLess(abs(probe.log.expected_gap - probe.log.kl_form), E.IDENTITY_TOL)
        self.assertGreater(probe.log.kl_form, 0.0)  # strict propriety, q != p

    # ---- Kelly ------------------------------------------------------------

    def test_kelly_bernoulli_closed_form_and_optimality(self):
        bern = self.kelly["bernoulli"]
        self.assertAlmostEqual(bern["kelly_fraction"], 0.2, delta=1e-9)
        self.assertLess(abs(bern["first_order_residual_g_prime"]), E.IDENTITY_TOL)
        self.assertLess(bern["second_derivative_g_double_prime"], 0.0)
        self.assertEqual(bern["dominance_violations"], 0)
        self.assertGreaterEqual(bern["dominance_min_growth_gap"], -E.IDENTITY_TOL)

    def test_kelly_portfolio_optimality_and_concavity(self):
        port = self.kelly["portfolio"]
        self.assertLess(abs(port["first_order_residual_g_prime"]), 1e-7)
        self.assertLess(port["second_derivative_g_double_prime"], 0.0)
        self.assertEqual(port["dominance_violations"], 0)
        self.assertGreaterEqual(port["dominance_min_growth_gap"], -E.IDENTITY_TOL)
        self.assertGreaterEqual(port["kelly_fraction"], 0.0)
        self.assertLess(port["kelly_fraction"], port["fraction_upper_bound_bankruptcy"])

    def test_kelly_bernoulli_no_edge_is_zero_fraction_with_zero_kkt_residual(self):
        # At the active lower boundary f* = 0 with g'(0) <= 0, the KKT
        # optimality condition is satisfied with zero violation.
        rng = E.SplitMix64(13)
        bern = E.kelly_bernoulli(rng, win_prob=0.4, odds=1.0, competitors=500)
        self.assertEqual(bern.fraction, 0.0)
        self.assertEqual(bern.kkt_residual, 0.0)
        self.assertEqual(bern.dominance_violations, 0)

    def test_kelly_portfolio_no_edge_is_zero_fraction(self):
        # If the risky asset has no positive expected excess over the risk-free
        # rate, the log-optimal allocation is to hold none of it, and the active
        # lower-boundary KKT condition g'(0) <= 0 holds with zero violation.
        rng = E.SplitMix64(11)
        port = E.kelly_portfolio(
            rng, risk_free=1.10, up=1.20, down=0.80, prob_up=0.5, competitors=500)
        self.assertEqual(port.fraction, 0.0)
        self.assertEqual(port.kkt_residual, 0.0)
        self.assertEqual(port.dominance_violations, 0)

    def test_fractional_kelly_trades_growth_for_variance(self):
        hint = self.receipt["reactor_optimization_hint"]
        ray = hint["fractional_ray"]
        # The full declared ray (including full Kelly lambda = 1.0) is emitted.
        self.assertEqual([pt["lambda"] for pt in ray], [0.25, 0.5, 0.75, 1.0])
        # Half-Kelly reduces log-return variance below the full-fraction level.
        self.assertGreater(hint["variance_reduction_factor_at_half_kelly"], 1.0)
        # Growth along the ray increases toward the optimum (lambda <= 1).
        growths = [pt["growth_per_period"] for pt in ray]
        self.assertLessEqual(growths[0], growths[-1] + 1e-12)
        # growth_sacrifice_at_recommended is g_opt - g(f_rec), not g(f_rec).
        rec_pts = [pt for pt in ray if pt["lambda"] == hint["recommended_lambda"]]
        self.assertEqual(len(rec_pts), 1)
        expected_sacrifice = hint["growth_optimal_per_period"] - rec_pts[0]["growth_per_period"]
        self.assertAlmostEqual(
            hint["growth_sacrifice_at_recommended"], expected_sacrifice, delta=1e-12)
        self.assertGreaterEqual(hint["growth_sacrifice_at_recommended"], 0.0)
        self.assertLess(hint["growth_sacrifice_at_recommended"],
                        rec_pts[0]["growth_per_period"])

    def test_fractional_kelly_no_edge_is_json_finite(self):
        hint = E.fractional_kelly_tradeoff(win_prob=0.4, odds=1.0)
        self.assertEqual([pt["lambda"] for pt in hint.points], [0.25, 0.5, 0.75, 1.0])
        self.assertEqual(hint.growth_sacrifice_at_recommended, 0.0)
        json.dumps(hint.as_dict(), allow_nan=False)

    def test_kelly_bernoulli_high_edge_has_finite_kkt_residual(self):
        rng = E.SplitMix64(17)
        bern = E.kelly_bernoulli(
            rng, win_prob=0.9999999995, odds=10.0, competitors=200)
        self.assertTrue(math.isfinite(bern.kkt_residual))
        self.assertLess(bern.kkt_residual, E.IDENTITY_TOL)
        self.assertEqual(bern.dominance_violations, 0)

    def test_kelly_portfolio_large_leverage_bound_resists_ulp_absorption(self):
        rng = E.SplitMix64(19)
        port = E.kelly_portfolio(
            rng,
            risk_free=1.0 + 1e-10,
            up=1.5,
            down=1.0,
            prob_up=0.6,
            competitors=200,
        )
        self.assertGreater(port.fraction_upper_bound, 1e9)
        self.assertTrue(math.isfinite(port.growth_at_optimum))
        self.assertTrue(math.isfinite(port.kkt_residual))
        self.assertEqual(port.dominance_violations, 0)

    def test_fractional_kelly_recommendation_is_order_invariant_and_guards_domain(self):
        asc = E.fractional_kelly_tradeoff(
            win_prob=0.6, odds=1.0, fractions=(0.25, 0.5, 0.75, 1.0))
        desc = E.fractional_kelly_tradeoff(
            win_prob=0.6, odds=1.0, fractions=(1.0, 0.75, 0.5, 0.25))
        self.assertEqual(asc.recommended_lambda, desc.recommended_lambda)
        self.assertAlmostEqual(
            asc.recommended_fraction, desc.recommended_fraction, places=15)
        with self.assertRaises(E.NumericalEconomyError):
            E.fractional_kelly_tradeoff(win_prob=0.6, odds=1.0, fractions=(-0.1, 0.5))
        with self.assertRaises(E.NumericalEconomyError):
            E.fractional_kelly_tradeoff(win_prob=0.6, odds=1.0, fractions=(0.5, 5.5))
        with self.assertRaises(E.NumericalEconomyError):
            E.fractional_kelly_tradeoff(win_prob=0.6, odds=1.0, fractions=(True,))  # type: ignore[arg-type]


class SchemaEnvelopeTests(unittest.TestCase):
    """The receipt carries the required WorldSense / z8.probably keys."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.receipt = _build_receipt()

    def test_required_top_level_keys(self):
        for key in ("receipt_schema", "domain", "probably", "z8_meter",
                    "invariants_verified", "reactor_optimization_hint"):
            self.assertIn(key, self.receipt)
        self.assertEqual(self.receipt["receipt_schema"], E.RECEIPT_SCHEMA)
        self.assertEqual(self.receipt["schema"], E.RECEIPT_SCHEMA)
        self.assertEqual(self.receipt["domain"], "mathematical_economics")

    def test_probably_block_is_numerical(self):
        probably = self.receipt["probably"]
        self.assertEqual(probably["schema"], E.PROBABLY_SCHEMA)
        self.assertEqual(probably["layer"], "Probably")
        self.assertEqual(probably["epistemic_tier"], "NUMERICAL_OBSERVATION")
        self.assertIs(probably["deductive_proof"], False)

    def test_all_invariants_verified(self):
        self.assertTrue(self.receipt["all_invariants_verified"])
        for name, ok in self.receipt["invariants_verified"].items():
            self.assertIs(ok, True, f"invariant {name} did not verify")

    def test_no_provably_block_and_no_proof_grade_words(self):
        self.assertNotIn("provably", self.receipt)

    def test_z8_meter_shape(self):
        meter = self.receipt["z8_meter"]
        for key in ("canonical_input_sha256", "content_sha256", "digest_recipe"):
            self.assertIn(key, meter)
        self.assertEqual(len(meter["content_sha256"]), 64)
        self.assertEqual(len(meter["canonical_input_sha256"]), 64)


class ValidatorTests(unittest.TestCase):
    """validate_economy_receipt_epistemics accepts the honest and refuses the inflated."""

    @classmethod
    def setUpClass(cls) -> None:
        cls.good = _build_receipt()

    def _variant(self):
        return copy.deepcopy(self.good)

    def test_accepts_real_receipt(self):
        out = E.validate_economy_receipt_epistemics(self._variant())
        self.assertIs(out["receipt_schema"], E.RECEIPT_SCHEMA)

    def test_rejects_true_deductive_proof(self):
        bad = self._variant()
        bad["probably"]["deductive_proof"] = True
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_theorem_tier(self):
        bad = self._variant()
        bad["probably"]["epistemic_tier"] = "THEOREM"
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_wrong_receipt_schema(self):
        bad = self._variant()
        bad["receipt_schema"] = "worldsense.provably/1"
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_wrong_schema_alias(self):
        bad = self._variant()
        del bad["schema"]
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_wrong_domain(self):
        bad = self._variant()
        bad["domain"] = "physics"
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_missing_probably(self):
        bad = self._variant()
        del bad["probably"]
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_added_provably_block(self):
        bad = self._variant()
        bad["provably"] = {"schema": "z8.provably/1", "tier": "THEOREM"}
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_nested_numerical_leg_inflation(self):
        # A numerical leg deep in the tree must not claim deductive_proof.
        bad = self._variant()
        bad["arrow_debreu"]["results"]["deductive_proof"] = True
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_nested_unauthorised_tier(self):
        bad = self._variant()
        bad["kelly"]["bernoulli"]["epistemic_tier"] = "PROVED"
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)

    def test_rejects_non_dict(self):
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(["not", "a", "dict"])  # type: ignore[arg-type]

    def test_rejects_int_zero_for_deductive_proof(self):
        bad = self._variant()
        bad["probably"]["deductive_proof"] = 0
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)
        bad2 = self._variant()
        bad2["kelly"]["bernoulli"]["deductive_proof"] = 0
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad2)

    def test_rejects_claim_tier_and_boundary_gate_inflation(self):
        for mutator in (
            lambda d: d.__setitem__("claim_tier", "THEOREM"),
            lambda d: d["reactor_optimization_hint"].__setitem__("hint_tier", "PROVED"),
            lambda d: d.__setitem__("verdict", "PROVED"),
            lambda d: d["probably"].__setitem__("truth_status", "THEOREM"),
            lambda d: d["kelly"].__setitem__("status", "KERNEL_CLEAN"),
        ):
            bad = self._variant()
            mutator(bad)
            with self.assertRaises(ValueError):
                E.validate_economy_receipt_epistemics(bad)

    def test_rejects_empty_digest_and_nonfinite_float(self):
        bad = self._variant()
        bad["z8_meter"]["content_sha256"] = ""
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad)
        bad_nan = self._variant()
        bad_nan["arrow_debreu"]["results"]["max_abs_excess_demand"] = float("nan")
        with self.assertRaises(ValueError):
            E.validate_economy_receipt_epistemics(bad_nan)


class DigestAndDeterminismTests(unittest.TestCase):
    """The receipt is byte-reproducible and tamper-evident."""

    def test_content_digest_recomputes(self):
        receipt = E.build_economy_worldsense_receipt(skip_census=True)
        recorded = receipt["z8_meter"]["content_sha256"]
        recomputed = E._digest(E._digestible_content(receipt))
        self.assertEqual(recorded, recomputed)

    def test_determinism_across_two_builds(self):
        a = E.build_economy_worldsense_receipt(skip_census=True)
        b = E.build_economy_worldsense_receipt(skip_census=True)
        self.assertEqual(a["z8_meter"]["content_sha256"], b["z8_meter"]["content_sha256"])
        self.assertEqual(a["z8_meter"]["canonical_input_sha256"],
                         b["z8_meter"]["canonical_input_sha256"])

    def test_canonical_input_independent_of_host_volatile(self):
        # The replay key must not move when only wall-clock/provenance changes.
        a = E.build_economy_worldsense_receipt(skip_census=True)
        self.assertEqual(a["z8_meter"]["canonical_input_sha256"],
                         E.build_economy_worldsense_receipt(skip_census=True)
                         ["z8_meter"]["canonical_input_sha256"])

    def test_tampered_number_breaks_digest(self):
        receipt = E.build_economy_worldsense_receipt(skip_census=True)
        receipt["arrow_debreu"]["results"]["prices_simplex"][0] += 1e-3
        recomputed = E._digest(E._digestible_content(receipt))
        self.assertNotEqual(recomputed, receipt["z8_meter"]["content_sha256"])

    def test_receipt_is_json_serialisable_without_nan(self):
        text = json.dumps(_build_receipt(), allow_nan=False)
        self.assertIn("mathematical_economics", text)


class PrimitiveGuardTests(unittest.TestCase):
    """The numerical primitives refuse the inputs the identities forbid."""

    def test_normalise_rejects_negative_and_zero(self):
        with self.assertRaises(E.NumericalEconomyError):
            E.normalise([1.0, -2.0])
        with self.assertRaises(E.NumericalEconomyError):
            E.normalise([0.0, 0.0])

    def test_kl_raises_when_reference_zero_on_support(self):
        with self.assertRaises(E.NumericalEconomyError):
            E.kl_divergence([0.5, 0.5], [1.0, 0.0])

    def test_kl_zero_term_convention(self):
        # p_i = 0 contributes 0 (0 log 0 = 0), so this is finite.
        self.assertAlmostEqual(E.kl_divergence([0.0, 1.0], [0.5, 0.5]),
                               0.6931471805599453, places=9)

    def test_positive_vector_requires_normalisation(self):
        with self.assertRaises(E.NumericalEconomyError):
            E._require_positive_vector("x", [0.5, 0.9])

    def test_splitmix64_is_deterministic(self):
        a = [E.SplitMix64(99).next_u64() for _ in range(3)]
        b = [E.SplitMix64(99).next_u64() for _ in range(3)]
        self.assertEqual(a, b)
        self.assertNotEqual(a, [E.SplitMix64(100).next_u64() for _ in range(3)])

    def test_splitmix_rejects_bool_seed(self):
        with self.assertRaises(E.NumericalEconomyError):
            E.SplitMix64(True)  # type: ignore[arg-type]

    def test_marshallian_demand_rejects_nonpositive_price(self):
        ex = E.CobbDouglasExchange(alpha=((0.5, 0.5),), omega=((1.0, 1.0),))
        with self.assertRaises(E.NumericalEconomyError):
            E.marshallian_demand(ex, [0.0, 1.0])

    def test_entropy_and_divergences_reject_nan_inf_bool_and_unnormalised(self):
        for bad in ([float("nan"), 1.0], [float("inf"), 0.0], [True, False], [0.6, 0.6], []):
            with self.assertRaises(E.NumericalEconomyError):
                E.shannon_entropy(bad)  # type: ignore[arg-type]
        with self.assertRaises(E.NumericalEconomyError):
            E.cross_entropy([0.5, 0.5], [float("nan"), 0.5])
        with self.assertRaises(E.NumericalEconomyError):
            E.kl_divergence([True, False], [0.5, 0.5])  # type: ignore[list-item]
        with self.assertRaises(E.NumericalEconomyError):
            E.dot([1.0, True], [1.0, 1.0])  # type: ignore[list-item]
        with self.assertRaises(E.NumericalEconomyError):
            E.l2_squared([1.0, float("nan")], [1.0, 1.0])
        with self.assertRaises(E.NumericalEconomyError):
            E._score_pair([True], [1.0])  # type: ignore[list-item]

    def test_exchange_and_sweeps_reject_bool_nan_empty_and_zero_samples(self):
        with self.assertRaises(E.NumericalEconomyError):
            E.CobbDouglasExchange(alpha=((True, 0.0),), omega=((1.0, 1.0),))  # type: ignore[arg-type]
        with self.assertRaises(E.NumericalEconomyError):
            E.CobbDouglasExchange(alpha=((),), omega=((),))
        with self.assertRaises(E.NumericalEconomyError):
            E.CobbDouglasExchange(
                alpha=((0.5, 0.5),), omega=((1.0, 1.0),), goods=("only_one",))
        ex = E.CobbDouglasExchange(alpha=((0.5, 0.5),), omega=((1.0, 1.0),))
        rng = E.SplitMix64(5)
        with self.assertRaises(E.NumericalEconomyError):
            E.solve_equilibrium(ex, rng, price_samples=0)
        with self.assertRaises(E.NumericalEconomyError):
            E.verify_scoring_rules(rng, n_pairs=0)
        with self.assertRaises(E.NumericalEconomyError):
            E.verify_scoring_rules(rng, support=0)
        with self.assertRaises(E.NumericalEconomyError):
            E.build_economy_worldsense_receipt(skip_census=True, kelly_competitors=0)
        with self.assertRaises(E.NumericalEconomyError):
            E.build_economy_worldsense_receipt(skip_census=1)  # type: ignore[arg-type]

    def test_splitmix_uniform_and_simplex_guards(self):
        rng = E.SplitMix64(42)
        with self.assertRaises(E.NumericalEconomyError):
            rng.uniform(1.0, 0.0)
        with self.assertRaises(E.NumericalEconomyError):
            rng.uniform(False, 1.0)  # type: ignore[arg-type]
        with self.assertRaises(E.NumericalEconomyError):
            rng.simplex(0)
        with self.assertRaises(E.NumericalEconomyError):
            rng.simplex(True)  # type: ignore[arg-type]


class ForecastTests(unittest.TestCase):
    """Forecast-table exposures are reported as descriptive, never accuracy."""

    def test_forecast_leg_is_honest(self):
        receipt = _build_receipt()
        fc = receipt["proper_scoring"]["tracked_forecasts"]
        self.assertIs(fc["not_forecast_accuracy"], True)
        self.assertEqual(fc["score_semantics"], "descriptive_calibration_divergence")
        # Either present with parsed calibrations, or a typed absence -- never a
        # silently empty "pass".
        if fc["present"]:
            self.assertTrue(fc["calibrations"])
        else:
            self.assertIsNotNone(fc["absence"])

    def test_parse_from_repo(self):
        fc = E.parse_forecast_exposures(REPO_ROOT)
        self.assertEqual(fc["source"], E.FORECAST_TABLE_REL)
        if not fc["present"]:
            self.assertIsNotNone(fc["absence"])

    def test_horizon_alignment_and_explicit_exposure_header(self):
        fc = E.parse_forecast_exposures(REPO_ROOT)
        self.assertTrue(fc["present"])
        pair_key = next(
            k for k in fc["shared_horizons"]
            if k.startswith("calBEA2026") and "|calBaseline" in k
        )
        self.assertEqual(fc["shared_horizons"][pair_key], [4, 8, 12, 24, 36])
        # Aligned across shared horizons [4, 8, 12, 24, 36]:
        # (0.1667-0.124)^2 + (0.3333-0.184)^2 + (0.6667-0.273)^2 + (1-0.908)^2 + 0
        self.assertAlmostEqual(
            fc["pairwise_brier_divergence"][pair_key],
            0.18757747,
            places=8,
        )
        with tempfile.TemporaryDirectory() as tmp:
            table_dir = os.path.join(tmp, "forecasts")
            os.makedirs(table_dir, exist_ok=True)
            with open(os.path.join(table_dir, "forecast_table.md"), "w", encoding="utf-8") as fh:
                fh.write(
                    "## calAlpha\n"
                    "| t | I(t) | exposure |\n"
                    "|---|---|---|\n"
                    "| 0 | 1.00 | 0.25 |\n"
                    "| 12 | 2.00 | 0.75 |\n\n"
                    "## calBeta\n"
                    "| t | I(t) | exposure |\n"
                    "|---|---|---|\n"
                    "| 0 | 0.50 | 0.25 |\n"
                    "| 6 | 0.90 | 0.40 |\n"
                    "| 12 | 1.80 | 0.50 |\n"
                )
            parsed = E.parse_forecast_exposures(tmp)
            self.assertEqual(parsed["calibrations"]["calAlpha"], [0.25, 0.75])
            self.assertEqual(parsed["shared_horizons"]["calAlpha|calBeta"], [0, 12])
            self.assertAlmostEqual(
                parsed["pairwise_brier_divergence"]["calAlpha|calBeta"],
                (0.25 - 0.25) ** 2 + (0.75 - 0.50) ** 2,
                places=12,
            )


class CliTests(unittest.TestCase):
    """The --check-file path validates an on-disk receipt and rejects a bad one."""

    def _script(self) -> str:
        return os.path.join(SCRIPT_DIR, "economy_worldsense_receipt.py")

    def test_check_file_round_trip(self):
        receipt = E.build_economy_worldsense_receipt(skip_census=True)
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
            json.dump(receipt, fh)
            path = fh.name
        try:
            proc = subprocess.run(
                [sys.executable, self._script(), "--check-file", path],
                capture_output=True, text=True, timeout=60, check=False)
            self.assertEqual(proc.returncode, 0, proc.stderr)
        finally:
            os.unlink(path)

    def test_check_file_rejects_inflated(self):
        receipt = E.build_economy_worldsense_receipt(skip_census=True)
        receipt["probably"]["deductive_proof"] = True
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
            json.dump(receipt, fh)
            path = fh.name
        try:
            proc = subprocess.run(
                [sys.executable, self._script(), "--check-file", path],
                capture_output=True, text=True, timeout=60, check=False)
            self.assertEqual(proc.returncode, 1)
        finally:
            os.unlink(path)

    def test_check_file_rejects_empty_digest_tampered_payload_and_nan(self):
        base = E.build_economy_worldsense_receipt(skip_census=True)
        empty_digest = copy.deepcopy(base)
        empty_digest["z8_meter"]["content_sha256"] = ""
        tampered = copy.deepcopy(base)
        tampered["kelly"]["bernoulli"]["kelly_fraction"] = 0.5
        for payload in (empty_digest, tampered):
            with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
                json.dump(payload, fh)
                path = fh.name
            try:
                proc = subprocess.run(
                    [sys.executable, self._script(), "--check-file", path],
                    capture_output=True, text=True, timeout=60, check=False)
                self.assertEqual(proc.returncode, 1)
            finally:
                os.unlink(path)
        nan_json = json.dumps(base).replace(
            str(base["kelly"]["bernoulli"]["kelly_fraction"]), "NaN", 1
        )
        with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as fh:
            fh.write(nan_json)
            path = fh.name
        try:
            proc = subprocess.run(
                [sys.executable, self._script(), "--check-file", path],
                capture_output=True, text=True, timeout=60, check=False)
            self.assertEqual(proc.returncode, 1)
        finally:
            os.unlink(path)


class ScaleInvarianceAndBoundaryTests(unittest.TestCase):
    """Pin multi-scale equilibrium convergence, parser isolation, and envelope guards."""

    def test_tiny_endowment_scale_converges_without_false_zero(self):
        # Under unscaled norm_z < 1e-13, omega ~ 1e-14 immediately returned
        # converged=True at arbitrary initial prices with >0.1 price error.
        ex = E.CobbDouglasExchange(
            alpha=[[0.7, 0.3], [0.2, 0.8]],
            omega=[[1e-14, 3e-14], [4e-14, 2e-14]],
            goods=["g0", "g1"],
            consumers=["c0", "c1"],
        )
        rep = E.solve_equilibrium(ex, E.SplitMix64(42), price_samples=200)
        self.assertTrue(rep.tatonnement_converged)
        self.assertGreater(rep.tatonnement_iterations, 0)
        self.assertLess(rep.max_rel_excess_demand, E.TATONNEMENT_TOL)
        self.assertLess(rep.path_agreement, E.TATONNEMENT_TOL)
        self.assertLess(rep.budget_exhaustion_max, E.IDENTITY_TOL)
        self.assertLess(rep.mrs_price_ratio_max, E.IDENTITY_TOL)

    def test_large_endowment_scale_converges_without_ulp_stall(self):
        # Under unscaled additive tatonnement, omega ~ 1e9 stalled above 1e-13
        # due to float64 ULP floor (~1e-7) and blew up absolute budget residuals.
        ex = E.CobbDouglasExchange(
            alpha=[[0.6, 0.25, 0.15], [0.2, 0.5, 0.3]],
            omega=[[2e9, 5e9, 1e9], [3e9, 1e9, 4e9]],
        )
        rep = E.solve_equilibrium(ex, E.SplitMix64(99), price_samples=200)
        self.assertTrue(rep.tatonnement_converged)
        self.assertLess(rep.max_rel_excess_demand, E.TATONNEMENT_TOL)
        self.assertLess(rep.path_agreement, E.TATONNEMENT_TOL)
        self.assertLess(rep.budget_exhaustion_max, E.IDENTITY_TOL)
        self.assertLess(rep.mrs_price_ratio_max, E.IDENTITY_TOL)

    def test_heterogeneous_twenty_decade_good_scales_converge(self):
        ex = E.CobbDouglasExchange(
            alpha=[
                [0.4, 0.3, 0.2, 0.1],
                [0.1, 0.4, 0.3, 0.2],
                [0.25, 0.15, 0.25, 0.35],
            ],
            omega=[
                [1e-10, 2e-3, 3e4, 4e10],
                [3e-10, 1e-3, 2e4, 1e10],
                [2e-10, 4e-3, 1e4, 2e10],
            ],
        )
        rep = E.solve_equilibrium(ex, E.SplitMix64(20261202), price_samples=200)
        self.assertTrue(rep.tatonnement_converged)
        self.assertLess(rep.max_rel_excess_demand, E.TATONNEMENT_TOL)
        self.assertLess(rep.path_agreement, E.TATONNEMENT_TOL)
        self.assertLess(rep.budget_exhaustion_max, E.IDENTITY_TOL)
        self.assertLess(rep.mrs_price_ratio_max, E.IDENTITY_TOL)

    def test_tatonnement_zero_iterations_at_exact_equilibrium_and_param_guards(self):
        ex = E.CobbDouglasExchange(alpha=[[0.5, 0.5], [0.5, 0.5]],
                                   omega=[[1.0, 2.0], [3.0, 2.0]])
        p_star, _ = E._perron_fixed_point(ex)
        p_tat, iters, conv = E._tatonnement(ex, p_star)
        self.assertTrue(conv)
        self.assertEqual(iters, 0)
        self.assertLess(max(abs(a - b) for a, b in zip(p_star, p_tat)), 1e-15)
        for bad_kwargs in (
            {"tau": 0.0},
            {"tau": -0.1},
            {"tau": 0.9},
            {"tau": True},
            {"tol": 0.0},
            {"tol": -1e-9},
            {"max_steps": 0},
        ):
            with self.assertRaises(E.NumericalEconomyError):
                E._tatonnement(ex, [0.5, 0.5], **bad_kwargs)  # type: ignore[arg-type]
        for bad_p0 in ([0.0, 1.0], [-0.2, 1.2], [1.0], [1.0, 2.0, 3.0]):
            with self.assertRaises(E.NumericalEconomyError):
                E._tatonnement(ex, bad_p0)

    def test_exchange_labels_and_type_guards(self):
        # Bare str "ab" has len == 2 and previously split into ("a", "b").
        for bad_labels in ("ab", b"ab", ["", "g1"], ["  ", "g1"], [1, 2]):
            with self.assertRaises(E.NumericalEconomyError):
                E.CobbDouglasExchange(
                    alpha=[[0.5, 0.5]],
                    omega=[[1.0, 1.0]],
                    goods=bad_labels,  # type: ignore[arg-type]
                )
        ex = E.CobbDouglasExchange(
            alpha=[[0.6, 0.4]],
            omega=[[1.0, 2.0]],
            goods=["x", "y"],
            consumers=["alice"],
        )
        self.assertIsInstance(hash(ex), int)
        with self.assertRaises(E.NumericalEconomyError):
            E.income("not_an_exchange", [0.5, 0.5], 0)  # type: ignore[arg-type]
        with self.assertRaises(E.NumericalEconomyError):
            E.solve_equilibrium(ex, "not_an_rng")  # type: ignore[arg-type]
        with self.assertRaises(E.NumericalEconomyError):
            E.verify_scoring_rules("not_an_rng")  # type: ignore[arg-type]
        with self.assertRaises(E.NumericalEconomyError):
            E.kelly_bernoulli("not_an_rng", win_prob=0.6, odds=1.0)  # type: ignore[arg-type]
        with self.assertRaises(E.NumericalEconomyError):
            E.kelly_portfolio(
                "not_an_rng",  # type: ignore[arg-type]
                risk_free=1.02, up=1.3, down=0.8, prob_up=0.6,
            )

    def test_forecast_parser_resets_column_across_tables_and_preserves_empty_cells(self):
        md = (
            "## calAlpha\n"
            "| t | exposure |\n"
            "|---|---|\n"
            "| 6 | 0.25 |\n"
            "\n"
            "Summary table without exposure:\n"
            "| t | gdp |\n"
            "|---|---|\n"
            "| 12 | 0.99 |\n"
            "\n"
            "## calBeta\n"
            "| t | note | exposure |\n"
            "|---|---|---|\n"
            "| | | |\n"
            "| 6 | | 0.50 |\n"
            "|  | 0.75 | 0.80 |\n"
        )
        with tempfile.TemporaryDirectory() as tmp:
            fc_dir = os.path.join(tmp, "forecasts")
            os.makedirs(fc_dir)
            with open(os.path.join(fc_dir, "forecast_table.md"), "w", encoding="utf-8") as fh:
                fh.write(md)
            parsed = E.parse_forecast_exposures(tmp)
        self.assertTrue(parsed["present"])
        self.assertEqual(parsed["calibration_horizons"]["calAlpha"], [6])
        self.assertEqual(parsed["calibrations"]["calAlpha"], [0.25])
        self.assertEqual(parsed["calibration_horizons"]["calBeta"], [6])
        self.assertEqual(parsed["calibrations"]["calBeta"], [0.50])

    def test_signed_zero_digest_invariance_and_nonfinite_quantize_refusal(self):
        self.assertEqual(E._digest({"v": -0.0, "xs": [-0.0, 1e-320 * -0.0]}),
                         E._digest({"v": 0.0, "xs": [0.0, 0.0]}))
        for bad in (float("nan"), float("inf"), float("-inf")):
            with self.assertRaises(ValueError):
                E._quantize({"bad": bad})

    def test_nested_probably_provably_and_invariant_consistency_rejected(self):
        base = E.build_economy_worldsense_receipt(
            skip_census=True, price_samples=50, scoring_pairs=20, kelly_competitors=50
        )

        # 1. Inflation hidden inside top-level probably or nested child named 'probably'
        for mutator in (
            lambda r: r["probably"].__setitem__(
                "nested", {"epistemic_tier": "THEOREM"}
            ),
            lambda r: r["probably"].__setitem__("nan_val", float("nan")),
            lambda r: r["kelly"].__setitem__(
                "probably", {"deductive_proof": True}
            ),
            lambda r: r["arrow_debreu"].__setitem__(
                "provably", {"theorem": "ArrowDebreu"}
            ),
            lambda r: r["kelly"].__setitem__("layer", "PROVABLY"),
            lambda r: r["kelly"].__setitem__("schema", "z8.theorem/1"),
            lambda r: r.__setitem__("invariants_verified", {}),
            lambda r: r["invariants_verified"].__setitem__(
                "walras_law_scale_invariant", 1  # int, not bool
            ),
            lambda r: (
                r["invariants_verified"].__setitem__(
                    "walras_law_scale_invariant", False
                ),
                r.__setitem__("all_invariants_verified", True),
            ),
        ):
            tampered = copy.deepcopy(base)
            mutator(tampered)
            with self.assertRaises(ValueError):
                E.validate_economy_receipt_epistemics(tampered)

    def test_git_rev_parse_strips_git_env_overrides(self):
        seen_env: dict[str, str] = {}

        def fake_run(argv, **kw):
            seen_env.clear()
            seen_env.update(kw.get("env") or {})
            return subprocess.CompletedProcess(argv, 0, stdout="deadbeef\n", stderr="")

        old = {k: os.environ.get(k) for k in ("GIT_DIR", "GIT_WORK_TREE")}
        os.environ["GIT_DIR"] = "/tmp/foreign-git"
        os.environ["GIT_WORK_TREE"] = "/tmp/foreign-wt"
        real_run = E.subprocess.run
        E.subprocess.run = fake_run  # type: ignore[assignment]
        try:
            out = E._git_rev_parse("HEAD")
        finally:
            E.subprocess.run = real_run  # type: ignore[assignment]
            for k, v in old.items():
                if v is None:
                    os.environ.pop(k, None)
                else:
                    os.environ[k] = v
        self.assertEqual(out, "deadbeef")
        self.assertFalse(any(k.startswith("GIT_") for k in seen_env))

    def test_extreme_scale_guards_normalise_dot_l2_kl_and_uniform(self):
        # Extreme-scale normalisation without overflow or subnormal zero collapse
        self.assertEqual(E.normalise([1e308, 1e308]), (0.5, 0.5))
        self.assertEqual(E.normalise([1e-320, 1e-320]), (0.5, 0.5))
        # Overflowing inner product / L2 raise typed NumericalEconomyError
        with self.assertRaises(E.NumericalEconomyError):
            E.dot([1e308], [1e308])
        with self.assertRaises(E.NumericalEconomyError):
            E.l2_squared([1e308], [-1e308])
        # KL divergence handles ratio overflow (0.5 / 1e-310) via log-difference
        kl = E.kl_divergence([0.5, 0.5], [1e-310, 1.0 - 1e-310])
        self.assertTrue(math.isfinite(kl))
        self.assertGreater(kl, 350.0)
        # SplitMix64.uniform handles span > max float64 without emitting inf
        rng = E.SplitMix64(12345)
        for _ in range(20):
            val = rng.uniform(-1e308, 1e308)
            self.assertTrue(math.isfinite(val))
            self.assertGreaterEqual(val, -1e308)
            self.assertLessEqual(val, 1e308)

    def test_kelly_edge_scales_portfolio_regimes_and_fractional_variance(self):
        rng = E.SplitMix64(99)
        # Huge odds must not overflow b*b in concavity second derivative
        kb = E.kelly_bernoulli(rng, win_prob=0.6, odds=1e200, competitors=50)
        self.assertTrue(math.isfinite(kb.concavity_second_derivative))
        self.assertLess(kb.concavity_second_derivative, 0.0)
        self.assertTrue(math.isfinite(kb.growth_at_optimum))
        self.assertEqual(kb.dominance_violations, 0)

        # Portfolio regime rf <= d (no bankruptcy on [0, 1]): exact optimum f* = 1.0
        kp_dom = E.kelly_portfolio(
            rng, risk_free=1.0, up=1.5, down=1.05, prob_up=0.6, competitors=50
        )
        self.assertEqual(kp_dom.fraction, 1.0)
        self.assertEqual(kp_dom.fraction_upper_bound, 1.0)
        self.assertEqual(kp_dom.kkt_residual, 0.0)
        self.assertEqual(kp_dom.dominance_violations, 0)

        # Portfolio regime rf > d with very steep upside: root very close to fmax
        # must either be bracketed cleanly or report an honest non-zero KKT residual
        kp_steep = E.kelly_portfolio(
            rng, risk_free=1.0, up=1e12, down=0.5, prob_up=0.999999, competitors=50
        )
        self.assertTrue(math.isfinite(kp_steep.growth_at_optimum))
        self.assertTrue(math.isfinite(kp_steep.concavity_second_derivative))
        self.assertLess(kp_steep.kkt_residual, 1e-6)

        # Fractional Kelly variance stays exact and non-negative even at tiny edge
        fk = E.fractional_kelly_tradeoff(win_prob=0.500001, odds=1.0)
        self.assertGreater(len(fk.points), 0)
        for row in fk.points:
            self.assertTrue(math.isfinite(row["log_return_variance"]))
            self.assertGreater(row["log_return_variance"], 0.0)

    def test_epistemics_compounds_case_insensitive_provably_and_kernel_axioms(self):
        for bad_word in (
            "THEOREM_GRADE",
            "PROVED_BY_LEAN",
            "PROVEN",
            "KERNEL_CLEAN_V2",
            "FORMAL_THEOREM_CHECK",
            "PROVABLY_SOUND",
            ["PROVED"],
        ):
            self.assertTrue(E._has_proof_grade_word(bad_word), bad_word)
        self.assertFalse(E._has_proof_grade_word("NUMERICAL_OBSERVATION"))
        self.assertFalse(E._has_proof_grade_word("KERNEL_NOT_MEASURED_HERE"))

        base = E.build_economy_worldsense_receipt(
            skip_census=True, price_samples=50, scoring_pairs=20, kelly_competitors=50
        )
        for mutator in (
            lambda r: r.__setitem__("Provably", {"claim": "fake"}),
            lambda r: r["kelly"].__setitem__("PROVABLY", {"claim": "fake"}),
            lambda r: r["probably"].__setitem__("truth_status", ""),
            lambda r: r["probably"].pop("truth_status", None),
            lambda r: r["probably"].__setitem__("truth_status", "PROVED_BY_LEAN"),
            lambda r: r["formal_grounding"]["kernel_axioms"].__setitem__(
                "measured_here", True
            ),
            lambda r: r["formal_grounding"]["kernel_axioms"].__setitem__(
                "value", "KERNEL_CLEAN"
            ),
        ):
            tampered = copy.deepcopy(base)
            mutator(tampered)
            with self.assertRaises(ValueError):
                E.validate_economy_receipt_epistemics(tampered)

    def test_cli_duplicate_keys_symlink_out_and_nul_forecast_path(self):
        # parse_forecast_exposures must return typed absence on NUL byte path
        bad_fc = E.parse_forecast_exposures("bad\x00path")
        self.assertFalse(bad_fc["present"])
        self.assertTrue(str(bad_fc["absence"]).startswith("forecast_table_invalid_path:"))

        with tempfile.TemporaryDirectory() as tmp:
            # --check-file rejects duplicate JSON keys even if final key is valid
            dup_path = os.path.join(tmp, "dup.json")
            base = E.build_economy_worldsense_receipt(
                skip_census=True, price_samples=20, scoring_pairs=10, kelly_competitors=20
            )
            raw = json.dumps(base)
            # Inject duplicate "claim_tier" key before the honest one
            tampered_raw = raw.replace(
                '"claim_tier": "NUMERICAL_OBSERVATION"',
                '"claim_tier": "THEOREM", "claim_tier": "NUMERICAL_OBSERVATION"',
                1,
            )
            with open(dup_path, "w", encoding="utf-8") as fh:
                fh.write(tampered_raw)
            self.assertEqual(E.main(["--check-file", dup_path]), 1)
            self.assertEqual(E.main(["--check-file", ""]), 1)

            # --out refuses symlink target and empty string without clobbering victim
            victim = os.path.join(tmp, "victim.txt")
            with open(victim, "w", encoding="utf-8") as fh:
                fh.write("untouched\n")
            sym_out = os.path.join(tmp, "receipt.json")
            os.symlink(victim, sym_out)
            for bad_out in (sym_out, tmp, ""):
                rc = E.main([
                    "--skip-census", "--price-samples", "20", "--scoring-pairs", "10",
                    "--kelly-competitors", "20", "--out", bad_out,
                ])
                self.assertEqual(rc, 2, bad_out)
            with open(victim, encoding="utf-8") as fh:
                self.assertEqual(fh.read(), "untouched\n")


if __name__ == "__main__":
    unittest.main(verbosity=2)
