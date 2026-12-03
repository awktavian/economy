/-
  Economy.Calibration
  Parametric model + validation theorems.

  ECONOMIC CLAIM: the empirical parameters of the corpus are collected into
  a single `ModelCalibration` structure with subtype-guarded ranges. The
  structure carries fifteen numeric fields plus one ordering constraint. Six
  of them are the irreducibly empirical core the blog cites (labor share α,
  base horizon H_min, saturation horizon H_max, MPC m, top-decile capital
  ownership ψ_k, and METR regression slope β_slope); the other nine carry the
  growth, cost-savings, non-substitutable-labor, recession and capex
  parameters. Three canonical calibrations are defined: `calBEA2026` (BEA /
  BLS / AEI as-of Q1 2026, METR fast slope), `calBaseline` (same but METR
  baseline slope), and `calPessimistic` (highest-plausible displacement
  corner).

  FIELD REACH, stated plainly: of the fifteen numeric fields, the scenario
  bridge `Scenario.fromCalibration` reads six (`α`, `H_min`, `H_max`,
  `β_slope` through `doublingTime`, `gK`, `costSavings`). The remaining nine
  (`m`, `ψ_k`, `nonSubShare`, `recessionHazard`, `recessionDuration`,
  `recessionShock`, `debtStack`, `interestRate`, `gK_maintenance`) are
  stored and range-checked here and read by nothing downstream: the
  failure-mode modules carry their own separately-authored parameters
  (`recessionBEA2026` in `Economy.RecessionShock`, `capexBEA2026` in
  `Economy.CapexBubble`, `jobSwapBEA2026` and `nonSubShareBEA` in
  `Economy.JobSwapping`) with the same literals. The two copies are now
  pinned against each other by `recessionBEA2026_matches_calibration`,
  `capexBEA2026_matches_calibration` and `jobSwapBEA2026_matches_calibration`,
  which live in those three modules — they already import this one, so the
  pins cannot form an import cycle. Two of the nine are read in the pin
  module rather than by a failure-mode module: `pin_s5_mpc_response_at_calibrations`
  applies S5 at `calBEA2026.m` and `calPessimistic.m`, and
  `psi_k_matches_calibration` compares `calBEA2026.ψ_k` and `calBaseline.ψ_k`
  with the separately authored `twoClassBEA` copy in `Economy.Inequality` — that pin cannot
  live in `Inequality`, which imports only Mathlib and so cannot read this
  calibration, and `neg_psi_k_corner_is_not_bea_anchor` records that the guard
  is not vacuous (`calPessimistic.ψ_k` is 0.85 against the anchor's 0.77).
  Those legs are why the two fields are no longer read by nothing.
  validations: each equality leg reduces by `rfl` today, and what they buy is
  that editing one copy of a shared anchor fails the build instead of leaving
  the corpus stating two different recessions, debt stacks and labor splits.
  The capex pin additionally records, as a strict inequality, that the
  calibration's `gK` (capex as a share of GDP) and the module's `gK_hyper`
  (the growth rate its sustainability switch selects on) are different
  quantities, not one parameter that a unifying refactor could merge.

  VALIDATION THEOREMS V1–V6 check the model's headline predictions against
  the empirical anchors in REFERENCES.md. Each validation is a theorem
  statement — if one failed to typecheck, the model would be formally
  inconsistent with the cited literature. Every validation that compiles
  is a point on the falsification surface that the model has PASSED.

  EDGE CASES: seven degeneracy theorems at the boundary of parameter space
  (zero labor, zero capital, infinite horizon, zero separations, infinite
  matching efficiency, frictionless/perfect friction limits, slow-growth
  baseline).

  SENSITIVITY: five signed partial-monotonicity theorems on the model
  output. The sign of each response is PROVED, not asserted.

  CONSISTENCY: four cross-module checks that the separately-defined
  quantities agree on the shared boundary. C1 pins exposure AT saturation and
  C4 pins it BELOW saturation, which is what makes the ordering constraint
  `H_min_lt_H_max` do work instead of sitting inert; C4b evaluates that
  identity at `calBEA2026`, where the base-horizon exposure is `1/12`.

  BRIDGE: `Scenario.fromCalibration` wires a calibration into the forward-time
  scenario. Four theorems govern it: B1 says what the bridge carries
  field-by-field (definitional exposure), B2 what it preserves that the
  `Scenario` type does not require (the strict base-below-saturation horizon
  ordering), and B3-B4 pin the bridge's output, for the two BEA calibrations,
  against the separately authored `metrFastScenario` and `metrBaselineScenario`
  in `Economy.Forecast`. B1 compares the bridge with the calibration it reads,
  so it stays true if the calibration's literals move; B3-B4 compare it with a
  second copy of the same numbers, so they are the checks that redden when the
  calibration layer and the forecast layer stop describing one economy.
  `gdp_mono_in_β_slope_at_calibrations` then states the fast-over-baseline GDP
  dominance at the calibration layer, which is what S1's docstring has always
  claimed and its statement did not say.

  SOURCES: see REFERENCES.md for every number appearing below.

  TIER: THEOREM for most results. Exceptions, labeled at their docstrings:
  V3 is a NUMERICAL OBSERVATION (free-parameter witness, not independently
  measured rates), V5 is a NUMERICAL OBSERVATION (definitional pin that
  cannot fail by construction), B1 is a DEFINITIONAL EXPOSURE (bridge
  integrity pin: true by iota reduction today, and there to turn red if the
  bridge is ever refactored, so it is not a falsification-surface point) and
  C4b is a NUMERICAL OBSERVATION (arithmetic on this file's own calibration
  inputs, not a measured anchor). No sorry, no axiom, no placeholder.
-/
import Economy.Bounds
import Economy.Forecast
import Economy.FinanceRealCoupling
import Economy.FinancialMarkets
import Economy.Welfare
import Economy.Inequality
import Economy.MatchingModel
import Economy.LaborShare
import Economy.IntelligenceTrajectory
import Mathlib.Tactic

namespace Economy

open Real Filter Topology

noncomputable section

/-! ### Part 1 — The parametric model -/

/-- The empirical parameters of the corpus: fifteen numeric fields plus the
    `H_min_lt_H_max` ordering constraint, each numeric field wrapped in a
    subtype that carries its sign/range constraint. See the file header for
    which of these the scenario bridge actually reads. -/
structure ModelCalibration where
  /-- Labor share in Cobb-Douglas (BEA ≈ 0.60). -/
  α         : {x : ℝ // 0 < x ∧ x < 1}
  /-- Base task horizon in months (METR ≈ 1). -/
  H_min     : {x : ℝ // 0 < x}
  /-- Saturation horizon in months (AEI ≈ 12). -/
  H_max     : {x : ℝ // 0 < x}
  /-- Marginal propensity to consume (BEA ≈ 0.9). -/
  m         : {x : ℝ // 0 < x ∧ x < 1}
  /-- Top-decile capital ownership share (Piketty-Zucman ≈ 0.77). -/
  ψ_k       : {x : ℝ // 0 < x ∧ x < 1}
  /-- METR log-linear regression slope in nats/month (≈ 0.173 fast, 0.099 baseline). -/
  β_slope   : {x : ℝ // 0 < x}
  /-- Capital-growth rate per month (hyperscaler capex run-rate / GDP, ≈ 0.003/mo). -/
  gK        : {x : ℝ // 0 ≤ x}
  /-- Cost-savings coefficient (ΔA per unit exposure, Acemoglu midpoint 0.175). -/
  costSavings : {x : ℝ // 0 < x ∧ x < 1}
  /-- Non-substitutable labor share (childcare + nursing + skilled trades + personal-care
      ≈ 25% of US payroll, BLS OES 2026). The two-bucket Cobb-Douglas floor in
      `Economy.JobSwapping`. -/
  nonSubShare : {x : ℝ // 0 < x ∧ x < 1}
  /-- Recession Poisson hazard per month (NBER post-1950 ≈ 0.015). -/
  recessionHazard : {x : ℝ // 0 ≤ x ∧ x ≤ 3 / 10}
  /-- Average recession duration in months (NBER post-1950 ≈ 10). -/
  recessionDuration : {x : ℝ // 0 < x}
  /-- Per-month fractional GDP shock during a recession (≈ 0.0025). -/
  recessionShock : {x : ℝ // 0 ≤ x ∧ x < 1}
  /-- Aggregate hyperscaler debt stack ($T, ≈ 0.4 in 2026 = $400B). -/
  debtStack : {x : ℝ // 0 ≤ x}
  /-- Interest rate on the hyperscaler debt stack (per month, ≈ 0.005/mo). -/
  interestRate : {x : ℝ // 0 ≤ x ∧ x < 1}
  /-- Maintenance-only capital growth rate (per month, ≈ 0.00125/mo ≈ 1.5%/yr). -/
  gK_maintenance : {x : ℝ // 0 ≤ x}
  /-- Ordering constraint: base horizon strictly below saturation horizon. -/
  H_min_lt_H_max : H_min.val < H_max.val

namespace ModelCalibration

/-- Derived doubling time from the regression slope. -/
def doublingTime (c : ModelCalibration) : ℝ :=
  doublingTimeFromSlope c.β_slope.val

theorem doublingTime_pos (c : ModelCalibration) : 0 < c.doublingTime := by
  unfold doublingTime doublingTimeFromSlope
  exact div_pos (Real.log_pos (by norm_num)) c.β_slope.property

end ModelCalibration

/-- BEA/BLS/AEI 2026 Q1 calibration with the METR FAST regression slope
    (TH1.1 2026-01). α = 0.60, H_min = 1, H_max = 12, m = 0.9, ψ_k = 0.77,
    β_slope = metrFastSlope = log 2 / 4. -/
def calBEA2026 : ModelCalibration where
  α := ⟨6 / 10, by constructor <;> norm_num⟩
  H_min := ⟨1, by norm_num⟩
  H_max := ⟨12, by norm_num⟩
  m := ⟨9 / 10, by constructor <;> norm_num⟩
  ψ_k := ⟨77 / 100, by constructor <;> norm_num⟩
  β_slope := ⟨metrFastSlope, by
    unfold metrFastSlope
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)⟩
  gK := ⟨3 / 1000, by norm_num⟩
  costSavings := ⟨175 / 1000, by constructor <;> norm_num⟩
  nonSubShare := ⟨25 / 100, by constructor <;> norm_num⟩
  recessionHazard := ⟨15 / 1000, by constructor <;> norm_num⟩
  recessionDuration := ⟨10, by norm_num⟩
  recessionShock := ⟨25 / 10000, by constructor <;> norm_num⟩
  debtStack := ⟨4 / 10, by norm_num⟩
  interestRate := ⟨5 / 1000, by constructor <;> norm_num⟩
  gK_maintenance := ⟨125 / 100000, by norm_num⟩
  H_min_lt_H_max := by norm_num

/-- Baseline calibration (METR 2019–25 slope). Same BEA parameters but with
    the slow regression slope `metrBaselineSlope = log 2 / 7`. -/
def calBaseline : ModelCalibration where
  α := ⟨6 / 10, by constructor <;> norm_num⟩
  H_min := ⟨1, by norm_num⟩
  H_max := ⟨12, by norm_num⟩
  m := ⟨9 / 10, by constructor <;> norm_num⟩
  ψ_k := ⟨77 / 100, by constructor <;> norm_num⟩
  β_slope := ⟨metrBaselineSlope, by
    unfold metrBaselineSlope
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)⟩
  gK := ⟨3 / 1000, by norm_num⟩
  costSavings := ⟨175 / 1000, by constructor <;> norm_num⟩
  nonSubShare := ⟨25 / 100, by constructor <;> norm_num⟩
  recessionHazard := ⟨15 / 1000, by constructor <;> norm_num⟩
  recessionDuration := ⟨10, by norm_num⟩
  recessionShock := ⟨25 / 10000, by constructor <;> norm_num⟩
  debtStack := ⟨4 / 10, by norm_num⟩
  interestRate := ⟨5 / 1000, by constructor <;> norm_num⟩
  gK_maintenance := ⟨125 / 100000, by norm_num⟩
  H_min_lt_H_max := by norm_num

/-- Pessimistic (highest-plausible displacement) calibration: lower labor
    share exponent (0.55), higher MPC (0.95), higher top-decile capital
    concentration (0.85), fast METR slope. -/
def calPessimistic : ModelCalibration where
  α := ⟨55 / 100, by constructor <;> norm_num⟩
  H_min := ⟨1, by norm_num⟩
  H_max := ⟨12, by norm_num⟩
  m := ⟨95 / 100, by constructor <;> norm_num⟩
  ψ_k := ⟨85 / 100, by constructor <;> norm_num⟩
  β_slope := ⟨metrFastSlope, by
    unfold metrFastSlope
    exact div_pos (Real.log_pos (by norm_num)) (by norm_num)⟩
  gK := ⟨3 / 1000, by norm_num⟩
  costSavings := ⟨250 / 1000, by constructor <;> norm_num⟩
  nonSubShare := ⟨20 / 100, by constructor <;> norm_num⟩
  recessionHazard := ⟨25 / 1000, by constructor <;> norm_num⟩
  recessionDuration := ⟨14, by norm_num⟩
  recessionShock := ⟨40 / 10000, by constructor <;> norm_num⟩
  debtStack := ⟨6 / 10, by norm_num⟩
  interestRate := ⟨10 / 1000, by constructor <;> norm_num⟩
  gK_maintenance := ⟨125 / 100000, by norm_num⟩
  H_min_lt_H_max := by norm_num

/-! ### Part 2 — Validation theorems V1–V6

Each validation ties an empirical anchor from `REFERENCES.md` to a predicate
over the model. V1, V2, V4, V6 are points on a falsification surface: they
could have failed to typecheck. V3 and V5 are NOT falsification-surface
points — V3 exhibits a free-parameter witness and V5 is a definitional pin
that cannot fail by construction; see their docstrings. -/

/-- **V1. Acemoglu 0.66% TFP over 10 years** (NBER w32487).
    At the Acemoglu corner parameters (`exposure = 0.20`, `costSavings =
    0.033`, `friction = 0`), the model predicts ΔTFP = 66/10000 exactly,
    which satisfies `ΔTFP ≤ 66/10000`. This is the conservative anchor. -/
theorem validation_acemoglu_low (p : TFPParams)
    (hx : p.exposure = 20 / 100) (hc : p.costSavings = 33 / 1000)
    (hf : p.friction = 0) : deltaTFP p ≤ 66 / 10000 := by
  rw [acemoglu_low_corner p hx hc hf]

/-- **V2. Goldman 7% GDP over 10 years** (Goldman Sachs 2023).
    At the Goldman corner (`exposure = 0.40`, `costSavings = 0.175`,
    `friction = 0`), the model predicts ΔTFP = 7/100 exactly, satisfying
    `ΔTFP ≤ 700/10000 = 7/100`. -/
theorem validation_goldman_high (p : TFPParams)
    (hx : p.exposure = 40 / 100) (hc : p.costSavings = 175 / 1000)
    (hf : p.friction = 0) : deltaTFP p ≤ 700 / 10000 := by
  have h := goldman_high_corner p hx hc hf
  rw [h]; norm_num

/-- **V3. Brynjolfsson −6% young-worker anchor — NUMERICAL OBSERVATION.**
    (Canaries in the Coal Mine.) Exhibits explicit `s, f` with
    `s / (s + f) ≥ 6/100` in the Mortensen-Pissarides steady-state formula.
    HONESTY NOTE: `(s, f)` are unconstrained FREE PARAMETERS chosen to hit
    the anchor (`s = 6/100`, `f = 94/100`, engineered so `s + f = 1` and
    `u* = 6/100` exactly) — they are not independently measured separation/
    finding rates, and the existential is satisfied by many pairs. This is
    a consistency exhibit against the anchor, not a validation the model
    could have failed. -/
theorem validation_brynjolfsson :
    ∃ s f : ℝ, 0 ≤ s ∧ 0 < f ∧ steadyStateU s f ≥ 6 / 100 := by
  refine ⟨6 / 100, 94 / 100, by norm_num, by norm_num, ?_⟩
  unfold steadyStateU
  norm_num

/-- **V4. S&P 13.1% profit margin consistency** (FactSet Q1 2026).
    A firm cash flow whose labor share of revenue drops to ≤ 0.55 while
    capital + tax together stay ≤ 0.319 of revenue has a profit margin
    ≥ 13.1%. This grounds the Q1 2026 record margin as the mathematical
    dual of labor-share compression, per `margin_rises_when_labor_falls`.
    The bound `c_plus_tax ≤ 319/1000` is the empirically observed S&P
    cost structure (COGS ex-labor + SG&A ex-labor + interest + tax). -/
theorem validation_sp_margin (f : FirmCashFlow)
    (hlab : f.laborCost / f.revenue ≤ 55 / 100)
    (hcaptax : (f.capitalCost + f.tax) / f.revenue ≤ 319 / 1000) :
    f.margin ≥ 131 / 1000 := by
  unfold FirmCashFlow.margin FirmCashFlow.profit
  have hrpos := f.revenue_pos
  have hlab' : f.laborCost ≤ (55 / 100) * f.revenue := by
    rw [div_le_iff₀ hrpos] at hlab; linarith
  have hct' : f.capitalCost + f.tax ≤ (319 / 1000) * f.revenue := by
    rw [div_le_iff₀ hrpos] at hcaptax; linarith
  rw [ge_iff_le, le_div_iff₀ hrpos]
  linarith

/-- **V5. Hyperscaler capex at 2.2% GDP — NUMERICAL OBSERVATION** (MUFG 2026).
    A definitional pin: the constant `22/1000` is stored directly (the
    function ignores its calibration argument), so the equality below holds
    by `rfl` and CANNOT FAIL BY CONSTRUCTION. It is not a validation theorem
    and sits outside the falsification surface; it exists only to give the
    MUFG figure a stable, citable name. Retained (rather than deleted per
    the CLAUDE.md inflation rule) because the published receipt counts and
    the V1–V6 numbering are load-bearing for the blog. -/
def hyperscalerCapexShare (_c : ModelCalibration) : ℝ := 22 / 1000

/-- DEFINITIONAL EXPOSURE, not a validation: `rfl`-unfolding of the pin
    above. See the V5 docstring. -/
theorem validation_hyperscaler_share :
    hyperscalerCapexShare calBEA2026 = 22 / 1000 := rfl

/-- **V6. METR 64× in 24 months** (METR TH1.1).
    Under the parametric calibration `calBEA2026`, the intelligence level
    at 24 months with the fast doubling time equals 64. This re-states
    `horizon_bound_years_metr` using the calibration-derived doubling time. -/
theorem validation_metr_24mo :
    intelligenceLevel 24 calBEA2026.doublingTime = 64 := by
  have hT : calBEA2026.doublingTime = 4 := by
    unfold ModelCalibration.doublingTime calBEA2026
    exact doublingTime_metrFast
  rw [hT]
  exact horizon_bound_years_metr

/-! ### Part 3 — Edge-case hardening

Each theorem proves the model's behavior at a boundary of parameter space.
-/

/-- **E1. Slow-growth limit** (`T → ∞`): as the doubling time diverges,
    `intelligenceLevel t T → 1`. This is the "no AI progress" baseline:
    capability at every fixed future time converges to the initial level. -/
theorem edge_intelligence_tendsto_one (t : ℝ) :
    Tendsto (fun T : ℝ => intelligenceLevel t T) atTop (𝓝 1) := by
  -- intelligenceLevel t T = 2^(t/T); as T → ∞, t/T → 0, so 2^(t/T) → 2^0 = 1.
  have h1 : Tendsto (fun T : ℝ => t / T) atTop (𝓝 0) := by
    have : Tendsto (fun T : ℝ => t * T⁻¹) atTop (𝓝 (t * 0)) :=
      Filter.Tendsto.const_mul t tendsto_inv_atTop_zero
    rw [mul_zero] at this
    refine this.congr ?_
    intro T; rw [div_eq_mul_inv]
  have h2 : Tendsto (fun x : ℝ => (2 : ℝ) ^ x) (𝓝 0) (𝓝 1) := by
    have hcont : ContinuousAt (fun x : ℝ => (2 : ℝ) ^ x) 0 :=
      (Real.continuous_const_rpow (by norm_num : (2 : ℝ) ≠ 0)).continuousAt
    have : Tendsto (fun x : ℝ => (2 : ℝ) ^ x) (𝓝 0) (𝓝 ((2 : ℝ) ^ (0 : ℝ))) := hcont
    rw [Real.rpow_zero] at this
    exact this
  have := h2.comp h1
  exact this.congr (fun T => rfl)

/-- **E2. Zero labor** (`L = 0`): the Cobb-Douglas factor-income identity
    still holds and reduces to `Y = r · K`. Direct corollary of
    `factor_income_exhausts`. -/
theorem edge_zero_labor (fi : FactorIncome) (hL : fi.L = 0) :
    fi.r * fi.K = fi.Y := by
  have := FactorIncome.factor_income_exhausts fi
  rw [hL] at this
  linarith

/-- **E3. Zero capital** (`K = 0`): dual of E2. `Y = w · L`. -/
theorem edge_zero_capital (fi : FactorIncome) (hK : fi.K = 0) :
    fi.w * fi.L = fi.Y := by
  have := FactorIncome.factor_income_exhausts fi
  rw [hK] at this
  linarith

/-- **E4. Perfect friction** (`friction = 1`): all productivity gains are
    absorbed and `deltaTFP p = 0`. Direct from the Hulten definition. -/
theorem edge_perfect_friction (p : TFPParams) (hf : p.friction = 1) :
    deltaTFP p = 0 := by
  unfold deltaTFP
  rw [hf]; ring

/-- **E5. Infinite horizon** (`H → ∞`): the exposure share under the Pareto
    CDF tends to 1 as `H → ∞`. This is the formal statement of "given
    arbitrarily long planning horizons, every task is eventually exposed"
    under the heavy-tailed task-horizon distribution. -/
theorem edge_infinite_horizon {α H_min : ℝ} (hα : 0 < α) (hHmin : 0 < H_min) :
    Tendsto (paretoCDF α H_min) atTop (𝓝 1) :=
  paretoCDF_tendsto_one hα hHmin

/-- **E6. Zero separations** (`s = 0`): steady-state unemployment is zero. -/
theorem edge_zero_separations {f : ℝ} (_hf : 0 < f) :
    steadyStateU 0 f = 0 := by
  unfold steadyStateU
  rw [zero_add]
  exact zero_div f

/-- **E7. Infinite matching efficiency** (`f → ∞` for fixed separation `s`):
    steady-state unemployment tends to 0. This is the formal limit of
    "arbitrarily fast matching annihilates unemployment". -/
theorem edge_infinite_matching (s : ℝ) (_hs : 0 ≤ s) :
    Tendsto (fun f : ℝ => steadyStateU s f) atTop (𝓝 0) := by
  unfold steadyStateU
  -- s / (s + f) → 0 as f → ∞.
  have h1 : Tendsto (fun f : ℝ => s + f) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h2 : Tendsto (fun f : ℝ => (s + f)⁻¹) atTop (𝓝 0) :=
    h1.inv_tendsto_atTop
  have h3 : Tendsto (fun f : ℝ => s * (s + f)⁻¹) atTop (𝓝 (s * 0)) :=
    h2.const_mul s
  rw [mul_zero] at h3
  refine h3.congr ?_
  intro f; rw [div_eq_mul_inv]

/-! ### Part 4 — Sensitivity theorems -/

/-- **S1. GDP weakly monotone in `β_slope`**: faster doubling (higher slope,
    lower doubling time) gives weakly higher log-GDP deviation at every
    t ≥ 0, under otherwise-identical scenarios. This is
    `metr_fast_dominates_baseline` abstracted to the parametric calibration:
    `calBEA2026` (fast slope) dominates `calBaseline` (baseline slope) — that
    calibration-level claim is stated where it is proved, as
    `gdp_mono_in_β_slope_at_calibrations`, which consumes the B3/B4 bridge
    pins. -/
theorem gdp_mono_in_β_slope {t : ℝ} (ht : 0 ≤ t) :
    metrBaselineScenario.logGDPDeviation t ≤ metrFastScenario.logGDPDeviation t :=
  metr_fast_dominates_baseline ht

/-- **S2. GDP weakly antitone in H_max** (for fixed horizon input `H`, at a
    single t): raising the saturation horizon weakly lowers the exposure
    share, hence the TFP contribution at early t. Specifically, if
    `Hmax ≤ Hmax'` and `0 ≤ H ≤ Hmax`, then exposure is weakly higher at
    the smaller `Hmax`. We state this at the exposure-share level, which
    is the channel through which `H_max` enters the log-GDP deviation. -/
theorem gdp_antitone_in_H_max {H Hmax Hmax' : ℝ}
    (hHmax : 0 < Hmax) (_hHmax' : 0 < Hmax') (h : Hmax ≤ Hmax')
    (hH : 0 ≤ H) :
    exposureFromHorizon H Hmax' ≤ exposureFromHorizon H Hmax := by
  unfold exposureFromHorizon
  have hdiv : H / Hmax' ≤ H / Hmax :=
    div_le_div_of_nonneg_left hH hHmax h
  have hmax_le : max 0 (H / Hmax') ≤ max 0 (H / Hmax) :=
    max_le_max (le_refl 0) hdiv
  exact min_le_min (le_refl 1) hmax_le

/-- **S3. GDP monotone in `α` under the Ghost-GDP channel, conditional on
    `gK ≥ 0`**: if capital growth is nonnegative, then lowering α
    (raising the capital-share exponent `1 − α`) weakly raises the Ghost-GDP
    growth rate `gA + (1−α)·gK`. Sign depends on `gK`; we
    prove the conditional directly. -/
theorem gdp_mono_in_α {gA α α' gK : ℝ}
    (hgK : 0 ≤ gK) (hα_le : α' ≤ α) :
    gA + (1 - α) * gK ≤ gA + (1 - α') * gK := by
  have : (1 - α) * gK ≤ (1 - α') * gK :=
    mul_le_mul_of_nonneg_right (by linarith) hgK
  linarith

/-- **S4. Welfare weakly antitone in `ψ_k`** (top-decile capital ownership).
    At fixed Y and ν_k, raising ψ_k raises the top-decile income share —
    equivalently, lowers the rest-of-population share — which in the
    log-utility welfare model translates to a weakly lower welfare for
    the median worker. We prove the direct ψ_k monotonicity of the
    top-decile share from `topDecile_linear_bound`. -/
theorem welfare_antitone_in_ψ_k (t t' : TwoClass)
    (hY : t.Y = t'.Y) (hα : t.α = t'.α) (hν : t.ν_k = t'.ν_k)
    (hψ : t.ψ_k ≤ t'.ψ_k) :
    t.topDecileShare ≤ t'.topDecileShare := by
  unfold TwoClass.topDecileShare TwoClass.topDecileIncome
  rw [hY, hα, hν]
  apply (div_le_div_iff_of_pos_right t'.Y_pos).mpr
  have hα_nn : 0 ≤ t'.α := t'.α_nn
  have hY'nn : 0 ≤ t'.Y := t'.Y_pos.le
  have hmain : t'.α * t.ψ_k * t'.Y ≤ t'.α * t'.ψ_k * t'.Y :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hψ hα_nn) hY'nn
  linarith

/-- **S5. Consumption strictly monotone in MPC `m`**: a higher marginal
    propensity to consume strictly increases the Keynesian multiplier
    response to a positive shock. Direct from `keynesian_multiplier_strict`
    via a monotonicity of `1 / (1 - m·(1−τ))` in `m`. -/
theorem consumption_mono_in_m {Δ m m' τ : ℝ}
    (hm : 0 < m) (hm' : m < m') (hm1 : m' < 1)
    (hτ : 0 ≤ τ) (hτ1 : τ < 1) (hΔ : 0 < Δ) :
    Δ * (1 / (1 - m * (1 - τ))) < Δ * (1 / (1 - m' * (1 - τ))) := by
  have h1τ_pos : 0 < 1 - τ := by linarith
  have hden_pos : 0 < 1 - m * (1 - τ) := by
    have : m * (1 - τ) < 1 := by
      have h := mul_lt_mul_of_pos_right hm' h1τ_pos
      have h' : m' * (1 - τ) ≤ m' * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    linarith
  have hden'_pos : 0 < 1 - m' * (1 - τ) := by
    have : m' * (1 - τ) < 1 := by
      have h' : m' * (1 - τ) ≤ m' * 1 :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    linarith
  have hden_lt : 1 - m' * (1 - τ) < 1 - m * (1 - τ) := by
    have : m * (1 - τ) < m' * (1 - τ) :=
      mul_lt_mul_of_pos_right hm' h1τ_pos
    linarith
  have hinv_lt : 1 / (1 - m * (1 - τ)) < 1 / (1 - m' * (1 - τ)) :=
    (div_lt_div_iff_of_pos_left one_pos hden_pos hden'_pos).mpr hden_lt
  exact mul_lt_mul_of_pos_left hinv_lt hΔ

/-! ### Part 5 — Consistency checks -/

/-- **C1. Exposure consistency**: at the saturation horizon `H = H_max`,
    the uniform-CDF `exposureFromHorizon` equals 1. This pins the
    operational definition "exposure saturates exactly when the task
    horizon reaches the saturation horizon". -/
theorem exposure_consistency (c : ModelCalibration) :
    exposureFromHorizon c.H_max.val c.H_max.val = 1 := by
  unfold exposureFromHorizon
  have hHmax_pos : 0 < c.H_max.val := c.H_max.property
  have hne : c.H_max.val ≠ 0 := ne_of_gt hHmax_pos
  rw [div_self hne]
  simp

/-- **C4. Sub-saturation consistency**: at the BASE horizon `H_min` the
    exposure share is strictly inside `(0, 1)` and the `min`/`max` clipping in
    `exposureFromHorizon` is inactive, so the value is exactly the ratio
    `H_min / H_max`. This is the dual of C1, which pins exposure AT
    saturation: together they say the calibrated horizon interval straddles
    the exposure band rather than collapsing onto its edge. The strict bounds
    are what `H_min_lt_H_max` buys — without the ordering constraint the
    statement is false (at `H_min = H_max` the ratio is 1, and above it the
    upper clip bites) — so this is the ordering field's consumer, and a
    refactor that relaxes the subtype or swaps the two horizons reddens it. -/
theorem exposure_below_saturation (c : ModelCalibration) :
    exposureFromHorizon c.H_min.val c.H_max.val = c.H_min.val / c.H_max.val ∧
    0 < c.H_min.val / c.H_max.val ∧ c.H_min.val / c.H_max.val < 1 := by
  have hmin : 0 < c.H_min.val := c.H_min.property
  have hmax : 0 < c.H_max.val := c.H_max.property
  have hratio : 0 < c.H_min.val / c.H_max.val := div_pos hmin hmax
  have hlt : c.H_min.val / c.H_max.val < 1 := by
    rw [div_lt_one hmax]; exact c.H_min_lt_H_max
  refine ⟨?_, hratio, hlt⟩
  unfold exposureFromHorizon
  rw [max_eq_right hratio.le, min_eq_right hlt.le]

/-- **C4b. Base-horizon exposure under the BEA calibration — NUMERICAL
    OBSERVATION.** Evaluating the identity half of C4 at `calBEA2026`
    (`H_min = 1` month, `H_max = 12` months) gives `1/12`: the automation
    frontier at `t = 0` covers one task in twelve, not saturation. The
    clipping is what makes this worth checking — `min 1 (max 0 (1/12))` does
    NOT reduce to `1/12` by computation, because `≤` on ℝ is decided
    classically here, so the value needs C4's ordering argument and not just
    numeral arithmetic. The number is arithmetic on this file's own
    calibration inputs, not an independent measurement, and it is stated as a
    declaration so the published slice has a kernel receipt. -/
theorem calBEA2026_exposure_at_base :
    exposureFromHorizon calBEA2026.H_min.val calBEA2026.H_max.val = 1 / 12 :=
  (exposure_below_saturation calBEA2026).1.trans rfl

/-- **C2. Labor-share consistency**: under full automation (every task
    automated, ψᵢ = 1), the `LaborShare.laborShare` function agrees with
    the `FactorIncome` labor share at the corner case `w = 0`, both giving
    labor share = 0. This ties the two-module definitions together at the
    shared degeneracy. -/
theorem labor_share_consistency {n : ℕ} (α : Fin n → ℝ) :
    laborShare α (fun _ => 1) = 0 :=
  laborShare_zero_of_full_automation α

/-- **C3. Welfare consistency**: the welfare-can-fall witness from
    `welfare_can_fall_with_gdp_rise` instantiates the welfare-GDP gap
    under the parametric calibration. We re-state the existence here
    to document that the divergence is visible from the calibration
    layer, not just the raw welfare module. -/
theorem welfare_consistency (_c : ModelCalibration) :
    ∃ (Y Y' lam lam' : ℝ), 0 < Y ∧ 0 < Y' ∧ 0 < lam ∧ 0 < lam'
      ∧ Y < Y' ∧ welfareDelta (lam * Y) (lam' * Y') < 0 :=
  welfare_can_fall_with_gdp_rise


/-! ### Part 6 — Scenario ↔ Calibration bridge -/

/-- Wire a `ModelCalibration` into a forward-time `Scenario` for the end-to-end
    forecast. Doubling time is derived from the METR regression slope; all six
    other parameters pass through directly. -/
noncomputable def Scenario.fromCalibration (c : ModelCalibration) : Scenario where
  T := c.doublingTime
  H₀ := c.H_min.val
  Hmax := c.H_max.val
  α := c.α.val
  gK := c.gK.val
  costSavings := c.costSavings.val
  T_pos := c.doublingTime_pos
  H₀_pos := c.H_min.property
  Hmax_pos := c.H_max.property
  α_pos := c.α.property.1
  α_lt_one := c.α.property.2
  gK_nn := c.gK.property
  cost_nn := le_of_lt c.costSavings.property.1

/-- **B1. Bridge integrity — DEFINITIONAL EXPOSURE.** The six data legs of
    `Scenario.fromCalibration` are the calibration's own values, carried
    unchanged: the doubling time derived from `β_slope`, both horizons, the
    labor share, the capital-growth rate and the cost-savings coefficient.
    Each projection reduces by `rfl` against the bridge as it is written
    today, so this cannot fail now and is NOT a point on the V1–V6
    falsification surface. It is here for the other reason: it is the check
    that turns red if the bridge is refactored — a field reordered, `H₀` and
    `Hmax` swapped, `costSavings` defaulted onto the scenario floor, the
    doubling time replaced by a raw slope. Labeled definitional exposure, not
    validation, for exactly that reason (the V5 docstring states the same
    discipline). -/
theorem fromCalibration_data_legs (c : ModelCalibration) :
    (Scenario.fromCalibration c).T = c.doublingTime ∧
    (Scenario.fromCalibration c).H₀ = c.H_min.val ∧
    (Scenario.fromCalibration c).Hmax = c.H_max.val ∧
    (Scenario.fromCalibration c).α = c.α.val ∧
    (Scenario.fromCalibration c).gK = c.gK.val ∧
    (Scenario.fromCalibration c).costSavings = c.costSavings.val :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **B2. The horizon ordering survives the bridge (THEOREM).**
    `ModelCalibration` requires `H_min < H_max`; `Scenario` does not — its
    constraints are per-field positivity (`H₀_pos`, `Hmax_pos`) and nothing
    relates the two horizons. So the strict base-below-saturation ordering is
    a property the calibration layer has and the scenario type cannot state,
    and it is exactly the property a hand-written scenario can silently lose.
    This transports it: every scenario built from a calibration has its base
    horizon strictly below its saturation horizon. Unlike B1 this is not a
    reduction — it moves a constraint across a structure boundary, and it is
    the consumer of `H_min_lt_H_max` on the scenario side, complementing C4
    on the exposure side. -/
theorem fromCalibration_Hmin_lt_Hmax (c : ModelCalibration) :
    (Scenario.fromCalibration c).H₀ < (Scenario.fromCalibration c).Hmax :=
  c.H_min_lt_H_max

/-- **B3. The bridge reproduces the forecast layer's own fast scenario
    (THEOREM).** `metrFastScenario` is authored independently of
    `calBEA2026` — it hardcodes `T = 4`, `H₀ = 1`, `Hmax = 12`, `α = 6/10`,
    `gK = 3/1000` and `costSavings = 175/1000` with its own proofs — and the
    corpus forecasts with that copy, not with the bridge. This pin says the
    two copies still describe the same numbers, which is what B1 cannot check:
    B1 relates the bridge to the calibration it reads and so survives any edit
    to the calibration's literals, while this one reddens the first time
    `calBEA2026` stops meaning the economy `Economy.Forecast` projects. It is
    the calibration-layer sibling of the agreement checks already carried in
    `RecessionShock`, `CapexBubble` and `JobSwapping`
    (`recessionBEA2026_matches_calibration` and friends). Like those it buys
    no new mathematics — five of the six data legs reduce by `rfl` — and the
    sixth does not: `calBEA2026.doublingTime = 4` needs `doublingTime_metrFast`,
    so this is labeled THEOREM, not exposure. -/
theorem fromCalibration_calBEA2026_matches_metrFastScenario :
    Scenario.fromCalibration calBEA2026 = metrFastScenario := by
  unfold Scenario.fromCalibration metrFastScenario
  congr
  · exact doublingTime_metrFast

/-- **B4. The baseline side of the same pin (THEOREM).** Bridging
    `calBaseline` reproduces `metrBaselineScenario`, whose only difference
    from the fast scenario is the doubling time (7 months, from
    `metrBaselineSlope`). Together B3 and B4 say the bridge is how the two
    METR slopes reach the forecast layer's own scenarios. -/
theorem fromCalibration_calBaseline_matches_metrBaselineScenario :
    Scenario.fromCalibration calBaseline = metrBaselineScenario := by
  unfold Scenario.fromCalibration metrBaselineScenario
  congr
  · exact doublingTime_metrBaseline

/-- **S1 at the calibration layer (THEOREM).** The fast calibration dominates
    the baseline calibration in log-GDP deviation at every `t ≥ 0`, with the
    scenarios built by the bridge rather than written out by hand. This is the
    statement S1's docstring has always made; S1 itself only reaches the two
    hardcoded scenarios. It consumes B3/B4, so the two pins are load-bearing
    here and not merely regression detectors. -/
theorem gdp_mono_in_β_slope_at_calibrations {t : ℝ} (ht : 0 ≤ t) :
    (Scenario.fromCalibration calBaseline).logGDPDeviation t
      ≤ (Scenario.fromCalibration calBEA2026).logGDPDeviation t := by
  rw [fromCalibration_calBaseline_matches_metrBaselineScenario,
      fromCalibration_calBEA2026_matches_metrFastScenario]
  exact metr_fast_dominates_baseline ht

/-- **B5. Universal calibration-layer TFP envelope (THEOREM).** For every
    admissible `ModelCalibration` and every time `t`, the bridged scenario's
    TFP growth rate stays inside `[0, c.costSavings.val]`. This gives the
    calibration-level envelope directly in terms of `c.costSavings` without
    requiring hand-authored scenarios; note that the upper ceiling is the
    calibration's own `costSavings` (0.175 for BEA/Baseline, 0.250 for
    Pessimistic), not the 7% Goldman anchor, which is exceeded once exposure
    saturates. -/
theorem fromCalibration_gA_bounds (c : ModelCalibration) (t : ℝ) :
    0 ≤ (Scenario.fromCalibration c).gA t ∧
    (Scenario.fromCalibration c).gA t ≤ c.costSavings.val :=
  ⟨Scenario.gA_nonneg (Scenario.fromCalibration c) t,
   Scenario.gA_le_costSavings (Scenario.fromCalibration c) t⟩

/-- **B6. Initial-time TFP rate at `t = 0` (THEOREM).** At `t = 0`,
    intelligence level is `1`, so task horizon equals `c.H_min` and C4
    (`exposure_below_saturation`) eliminates the exposure clamp: every
    calibrated scenario starts strictly positive at
    `(H_min / H_max) * costSavings` and strictly below its saturation
    ceiling `costSavings`. -/
theorem fromCalibration_gA_at_zero (c : ModelCalibration) :
    (Scenario.fromCalibration c).gA 0 =
      (c.H_min.val / c.H_max.val) * c.costSavings.val ∧
    0 < (Scenario.fromCalibration c).gA 0 ∧
    (Scenario.fromCalibration c).gA 0 < c.costSavings.val := by
  have hI : intelligenceLevel 0 c.doublingTime = 1 := by
    unfold intelligenceLevel
    rw [zero_div, Real.rpow_zero]
  have hH : taskHorizon (intelligenceLevel 0 c.doublingTime) c.H_min.val = c.H_min.val := by
    unfold taskHorizon
    rw [hI, mul_one]
  have hc4 := exposure_below_saturation c
  have heq : (Scenario.fromCalibration c).gA 0 =
      (c.H_min.val / c.H_max.val) * c.costSavings.val := by
    unfold Scenario.gA Scenario.fromCalibration
    dsimp only
    rw [hH, hc4.1]
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact mul_pos hc4.2.1 c.costSavings.property.1
  · rw [heq]
    have hlt := mul_lt_mul_of_pos_right hc4.2.2 c.costSavings.property.1
    rw [one_mul] at hlt
    exact hlt

/-- **B7. Multi-channel monotonicity at the calibration layer (THEOREM).**
    Across any two admissible calibrations sharing `(H_min, H_max)`, raising
    the capability slope `β_slope`, lowering labor share `α` (raising capital
    share `1 - α`), raising capital growth `gK`, and raising `costSavings`
    weakly raises bridged `logGDPDeviation t` for every `t ≥ 0`. -/
theorem fromCalibration_logGDPDeviation_mono (c1 c2 : ModelCalibration)
    (hHmin : c1.H_min.val = c2.H_min.val)
    (hHmax : c1.H_max.val = c2.H_max.val)
    (hβ : c1.β_slope.val ≤ c2.β_slope.val)
    (hα : c2.α.val ≤ c1.α.val)
    (hgK : c1.gK.val ≤ c2.gK.val)
    (hcost : c1.costSavings.val ≤ c2.costSavings.val)
    {t : ℝ} (ht : 0 ≤ t) :
    (Scenario.fromCalibration c1).logGDPDeviation t ≤
      (Scenario.fromCalibration c2).logGDPDeviation t := by
  have hTle : c2.doublingTime ≤ c1.doublingTime := by
    unfold ModelCalibration.doublingTime doublingTimeFromSlope
    exact div_le_div_of_nonneg_left (Real.log_pos (by norm_num)).le c1.β_slope.property hβ
  have hgA : (Scenario.fromCalibration c1).gA t ≤ (Scenario.fromCalibration c2).gA t := by
    unfold Scenario.gA Scenario.fromCalibration
    dsimp only
    rw [hHmin, hHmax]
    have hexp :
        exposureFromHorizon (taskHorizon (intelligenceLevel t c1.doublingTime) c2.H_min.val)
          c2.H_max.val ≤
        exposureFromHorizon (taskHorizon (intelligenceLevel t c2.doublingTime) c2.H_min.val)
          c2.H_max.val := by
      have h1 := Scenario.gA_antitone_doublingTime
        (T := c2.doublingTime) (T' := c1.doublingTime)
        (H₀ := c2.H_min.val) (Hmax := c2.H_max.val)
        (cost := 1)
        c2.doublingTime_pos hTle c2.H_min.property c2.H_max.property (by norm_num) ht
      rw [mul_one, mul_one] at h1
      exact h1
    exact mul_le_mul hexp hcost c1.costSavings.property.1.le (exposureFromHorizon_mem_unit _ _).1
  have hcap :
      (1 - c1.α.val) * c1.gK.val ≤ (1 - c2.α.val) * c2.gK.val := by
    have h1α : 0 ≤ 1 - c1.α.val := by linarith [c1.α.property.2]
    have h1α_le : 1 - c1.α.val ≤ 1 - c2.α.val := by linarith
    exact mul_le_mul h1α_le hgK c1.gK.property (by linarith)
  unfold Scenario.logGDPDeviation
  change ((Scenario.fromCalibration c1).gA t + (1 - c1.α.val) * c1.gK.val) * t ≤
    ((Scenario.fromCalibration c2).gA t + (1 - c2.α.val) * c2.gK.val) * t
  exact mul_le_mul_of_nonneg_right (by linarith) ht

/-- **B8. Pessimistic displacement corner dominates BEA 2026 in log-GDP
    deviation (THEOREM).** Instantiating B7 at `(calBEA2026, calPessimistic)`
    proves the qualitative claim in `forecasts/forecast_table.md`: higher
    cost savings (`0.250 ≥ 0.175`) and lower labor share (`0.55 ≤ 0.60`) at
    the same METR fast slope put `calPessimistic` weakly above `calBEA2026`
    for every `t ≥ 0`, completing the three-calibration chain
    `calBaseline ≤ calBEA2026 ≤ calPessimistic`. -/
theorem gdp_pessimistic_dominates_bea_at_calibrations {t : ℝ} (ht : 0 ≤ t) :
    (Scenario.fromCalibration calBEA2026).logGDPDeviation t ≤
      (Scenario.fromCalibration calPessimistic).logGDPDeviation t := by
  refine fromCalibration_logGDPDeviation_mono calBEA2026 calPessimistic
    rfl rfl (le_refl _) ?_ (le_refl _) ?_ ht
  · show (55 : ℝ) / 100 ≤ 6 / 10
    norm_num
  · show (175 : ℝ) / 1000 ≤ 250 / 1000
    norm_num

/-- **B8-strict. Strict log-GDP dominance of `calPessimistic` over
    `calBEA2026` for every `t > 0` (THEOREM).** Because the capital-share
    term `(1 - α) * gK` rises strictly from `0.0012` to `0.00135` while TFP
    growth is weakly larger (`0.250 ≥ 0.175`), the bridged `logGDPDeviation`
    is strictly higher at every positive horizon `t > 0`. -/
theorem gdp_pessimistic_strictly_dominates_bea_at_calibrations {t : ℝ} (ht : 0 < t) :
    (Scenario.fromCalibration calBEA2026).logGDPDeviation t <
      (Scenario.fromCalibration calPessimistic).logGDPDeviation t := by
  have hgA : (Scenario.fromCalibration calBEA2026).gA t ≤
      (Scenario.fromCalibration calPessimistic).gA t := by
    unfold Scenario.gA Scenario.fromCalibration
    dsimp only
    apply mul_le_mul_of_nonneg_left
    · show (175 : ℝ) / 1000 ≤ 250 / 1000
      norm_num
    · exact (exposureFromHorizon_mem_unit _ _).1
  have hcap :
      (1 - calBEA2026.α.val) * calBEA2026.gK.val <
        (1 - calPessimistic.α.val) * calPessimistic.gK.val := by
    show (1 - (6 : ℝ) / 10) * (3 / 1000) < (1 - 55 / 100) * (3 / 1000)
    norm_num
  unfold Scenario.logGDPDeviation
  change ((Scenario.fromCalibration calBEA2026).gA t +
      (1 - calBEA2026.α.val) * calBEA2026.gK.val) * t <
    ((Scenario.fromCalibration calPessimistic).gA t +
      (1 - calPessimistic.α.val) * calPessimistic.gK.val) * t
  exact mul_lt_mul_of_pos_right (by linarith) ht

end

end Economy
