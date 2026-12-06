/-
  Economy.CES
  Constant-elasticity-of-substitution aggregation between two tasks.

  ECONOMIC CLAIM: With CES aggregator Y = (α·y1^ρ + (1-α)·y2^ρ)^(1/ρ),
  ρ = (σ-1)/σ, the elasticity of substitution is σ. As σ → 1, the aggregator
  tends to Cobb-Douglas (fully proved below via the log-difference-quotient
  argument — `ces_to_cobb_douglas_limit`).
  The displacement-vs-productivity decomposition (Acemoglu-Restrepo 2022)
  follows from the sign of (σ-1).

  SOURCES:
  * Acemoglu & Restrepo (2022), "Tasks, Automation, and the Rise in U.S. Wage
    Inequality", Econometrica 90(5): 1973–2016. https://doi.org/10.3982/ECTA19815
  * Arrow, Chenery, Minhas, Solow (1961), "Capital-Labor Substitution and
    Economic Efficiency", Review of Economics and Statistics 43(3): 225–250.

  TIER: THEOREM for every result in this file, including the σ → 1
  Cobb-Douglas limit (`ces_to_cobb_douglas_limit`, kernel-checked ε-δ proof;
  formerly listed here as a CONJECTURE — that header note was stale). The
  marginal-rate-of-substitution identity and the Jensen-on-CES sandwich
  (Cobb-Douglas ≤ CES ≤ arithmetic mean for `0 < ρ ≤ 1`) are both formalized
  below (`ces_mrs_eq`, `log_cobb_le_log_ces`, `ces_le_arith_mean`).
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Tactic

namespace Economy

open Real

/-- Two-task CES aggregator in `ρ`-form (with `ρ ≠ 0`). This is the
    nonlinear change of variable `ρ = (σ-1)/σ`. -/
noncomputable def cesAggregate (ρ α y1 y2 : ℝ) : ℝ :=
  (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ)

/-- THEOREM: the inner CES sum is nonnegative when both inputs are nonnegative,
    weights are in [0,1], and ρ > 0 (so `y^ρ ≥ 0` via `Real.rpow_nonneg`). -/
theorem ces_inner_nonneg {ρ α y1 y2 : ℝ}
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ α * y1 ^ ρ + (1 - α) * y2 ^ ρ := by
  have hy1r : 0 ≤ y1 ^ ρ := Real.rpow_nonneg hy1 _
  have hy2r : 0 ≤ y2 ^ ρ := Real.rpow_nonneg hy2 _
  have h1α : 0 ≤ 1 - α := by linarith
  have : 0 ≤ α * y1 ^ ρ := mul_nonneg hα0 hy1r
  have : 0 ≤ (1 - α) * y2 ^ ρ := mul_nonneg h1α hy2r
  positivity

/-- THEOREM: CES aggregate is nonnegative (using `Real.rpow_nonneg`). -/
theorem cesAggregate_nonneg {ρ α y1 y2 : ℝ}
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    0 ≤ cesAggregate ρ α y1 y2 := by
  unfold cesAggregate
  exact Real.rpow_nonneg (ces_inner_nonneg hy1 hy2 hα0 hα1) _

/-- THEOREM: CES is symmetric under the swap `(α, y1, y2) ↔ (1-α, y2, y1)`. -/
theorem cesAggregate_swap (ρ α y1 y2 : ℝ) :
    cesAggregate ρ α y1 y2 = cesAggregate ρ (1 - α) y2 y1 := by
  unfold cesAggregate
  congr 1
  have : 1 - (1 - α) = α := by ring
  rw [this]; ring

/-- THEOREM: homogeneity of degree one. Scaling both inputs by `λ > 0`
    scales the aggregate by `λ`. This is the single most important property
    of a well-defined production function. -/
theorem cesAggregate_homogeneous {ρ α y1 y2 lam : ℝ}
    (hρ : ρ ≠ 0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hlam : 0 < lam) :
    cesAggregate ρ α (lam * y1) (lam * y2) = lam * cesAggregate ρ α y1 y2 := by
  unfold cesAggregate
  have hy1r : 0 ≤ y1 ^ ρ := Real.rpow_nonneg hy1 _
  have hy2r : 0 ≤ y2 ^ ρ := Real.rpow_nonneg hy2 _
  have h1α : 0 ≤ 1 - α := by linarith
  have hlam_nn : 0 ≤ lam := le_of_lt hlam
  have hl1 : (lam * y1) ^ ρ = lam ^ ρ * y1 ^ ρ :=
    Real.mul_rpow hlam_nn hy1
  have hl2 : (lam * y2) ^ ρ = lam ^ ρ * y2 ^ ρ :=
    Real.mul_rpow hlam_nn hy2
  rw [hl1, hl2]
  have hinner : α * (lam ^ ρ * y1 ^ ρ) + (1 - α) * (lam ^ ρ * y2 ^ ρ)
              = lam ^ ρ * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) := by ring
  rw [hinner]
  have hinner_nn : 0 ≤ α * y1 ^ ρ + (1 - α) * y2 ^ ρ :=
    ces_inner_nonneg hy1 hy2 hα0 hα1
  have hlam_rpow_nn : 0 ≤ lam ^ ρ := Real.rpow_nonneg hlam_nn _
  rw [Real.mul_rpow hlam_rpow_nn hinner_nn]
  have hlam_outer : (lam ^ ρ) ^ (1 / ρ) = lam := by
    rw [← Real.rpow_mul hlam_nn]
    have hmul : ρ * (1 / ρ) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  rw [hlam_outer]

/-- Helper: `f ρ := α · y1^ρ + (1-α) · y2^ρ` has derivative
    `α · log y1 + (1-α) · log y2` at `ρ = 0`, with `f 0 = 1`. -/
private lemma ces_inner_hasDerivAt {α y1 y2 : ℝ}
    (hy1 : 0 < y1) (hy2 : 0 < y2) :
    HasDerivAt (fun ρ : ℝ => α * y1 ^ ρ + (1 - α) * y2 ^ ρ)
      (α * Real.log y1 + (1 - α) * Real.log y2) 0 := by
  have h1 : HasDerivAt (fun ρ : ℝ => y1 ^ ρ) (y1 ^ (0 : ℝ) * Real.log y1) 0 :=
    (hasStrictDerivAt_const_rpow hy1 0).hasDerivAt
  have h2 : HasDerivAt (fun ρ : ℝ => y2 ^ ρ) (y2 ^ (0 : ℝ) * Real.log y2) 0 :=
    (hasStrictDerivAt_const_rpow hy2 0).hasDerivAt
  have h1' : HasDerivAt (fun ρ : ℝ => y1 ^ ρ) (Real.log y1) 0 := by
    simpa [Real.rpow_zero] using h1
  have h2' : HasDerivAt (fun ρ : ℝ => y2 ^ ρ) (Real.log y2) 0 := by
    simpa [Real.rpow_zero] using h2
  exact (h1'.const_mul α).add (h2'.const_mul (1 - α))

/-- THEOREM (Arrow-Chenery-Minhas-Solow 1961): as `ρ → 0`, the CES aggregator
    tends to the Cobb-Douglas aggregator `y1^α · y2^(1-α)`.

    Proof: `cesAggregate ρ = f(ρ)^(1/ρ) = exp(log(f(ρ))/ρ)` where
    `f(ρ) = α·y1^ρ + (1-α)·y2^ρ`. Since `f(0) = 1` and `f'(0) = α·log y1 +
    (1-α)·log y2`, the logarithmic difference quotient `log(f(ρ))/ρ` tends
    to `f'(0)`, and exponentiating gives `exp(α·log y1 + (1-α)·log y2) =
    y1^α · y2^(1-α)`. -/
theorem ces_to_cobb_douglas_limit (α y1 y2 : ℝ)
    (hα0 : 0 < α) (hα1 : α < 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ ρ, 0 < |ρ| → |ρ| < δ →
      |cesAggregate ρ α y1 y2 - y1 ^ α * y2 ^ (1 - α)| < ε := by
  -- Set up the limit L := α·log y1 + (1-α)·log y2 and target = exp L = y1^α·y2^(1-α).
  set L : ℝ := α * Real.log y1 + (1 - α) * Real.log y2 with hLdef
  have hα0' : 0 ≤ α := le_of_lt hα0
  have h1α : 0 ≤ 1 - α := by linarith
  -- f ρ := α·y1^ρ + (1-α)·y2^ρ, with f 0 = 1 and f'(0) = L.
  set f : ℝ → ℝ := fun ρ => α * y1 ^ ρ + (1 - α) * y2 ^ ρ with hfdef
  have hf0 : f 0 = 1 := by
    simp [f, Real.rpow_zero]
  have hfderiv : HasDerivAt f L 0 := ces_inner_hasDerivAt hy1 hy2
  -- g ρ := log (f ρ). Since f 0 = 1 > 0, g is differentiable at 0 with g'(0) = L/1 = L.
  have hf0pos : (0 : ℝ) < f 0 := by rw [hf0]; exact one_pos
  have hgderiv : HasDerivAt (fun ρ => Real.log (f ρ)) (L / f 0) 0 :=
    hfderiv.log (ne_of_gt hf0pos)
  have hgderiv' : HasDerivAt (fun ρ => Real.log (f ρ)) L 0 := by
    have : L / f 0 = L := by rw [hf0]; ring
    rw [this] at hgderiv; exact hgderiv
  -- At ρ=0, log(f 0) = log 1 = 0.
  have hg0 : Real.log (f 0) = 0 := by rw [hf0]; exact Real.log_one
  -- The difference quotient (log(f ρ) - log(f 0))/(ρ - 0) = log(f ρ)/ρ tends to L.
  have hquot : Filter.Tendsto (fun ρ : ℝ => Real.log (f ρ) / ρ)
      (nhdsWithin 0 {0}ᶜ) (nhds L) := by
    have hs := hgderiv'.tendsto_slope
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ρ hρ
    simp only [slope, vsub_eq_sub, smul_eq_mul, hg0, sub_zero]
    rw [div_eq_inv_mul]
  -- exp ∘ (log(f ρ)/ρ) → exp L = y1^α · y2^(1-α)
  have hexp : Filter.Tendsto (fun ρ : ℝ => Real.exp (Real.log (f ρ) / ρ))
      (nhdsWithin 0 {0}ᶜ) (nhds (Real.exp L)) :=
    (Real.continuous_exp.tendsto L).comp hquot
  -- exp L = y1^α * y2^(1-α)
  have hexpL : Real.exp L = y1 ^ α * y2 ^ (1 - α) := by
    show Real.exp (α * Real.log y1 + (1 - α) * Real.log y2) = y1 ^ α * y2 ^ (1 - α)
    rw [Real.exp_add, mul_comm α (Real.log y1), mul_comm (1 - α) (Real.log y2),
        ← Real.rpow_def_of_pos hy1, ← Real.rpow_def_of_pos hy2]
  -- For ρ ≠ 0 with f ρ > 0: cesAggregate ρ α y1 y2 = exp(log(f ρ)/ρ).
  have hces_eq : ∀ ρ : ℝ, 0 < f ρ → ρ ≠ 0 →
      cesAggregate ρ α y1 y2 = Real.exp (Real.log (f ρ) / ρ) := by
    intro ρ hfρ hρ
    unfold cesAggregate
    show (f ρ) ^ (1 / ρ) = Real.exp (Real.log (f ρ) / ρ)
    rw [Real.rpow_def_of_pos hfρ]
    ring_nf
  -- f ρ > 0 for all ρ (since y1, y2 > 0 and α ∈ (0,1))
  have hfpos : ∀ ρ : ℝ, 0 < f ρ := by
    intro ρ
    have h1 : 0 < y1 ^ ρ := Real.rpow_pos_of_pos hy1 _
    have h2 : 0 < y2 ^ ρ := Real.rpow_pos_of_pos hy2 _
    have hαy1 : 0 < α * y1 ^ ρ := mul_pos hα0 h1
    have h1αy2 : 0 < (1 - α) * y2 ^ ρ := mul_pos (by linarith) h2
    show 0 < α * y1 ^ ρ + (1 - α) * y2 ^ ρ
    linarith
  -- Now the ε-δ game.
  intro ε hε
  have hexp' := hexp
  rw [hexpL] at hexp'
  rw [Metric.tendsto_nhdsWithin_nhds] at hexp'
  obtain ⟨δ, hδpos, hδ⟩ := hexp' ε hε
  refine ⟨δ, hδpos, ?_⟩
  intro ρ hρabs hρδ
  have hρne : ρ ≠ 0 := by
    intro h; rw [h, abs_zero] at hρabs; exact lt_irrefl 0 hρabs
  have hρmem : ρ ∈ ({0}ᶜ : Set ℝ) := by
    simp [hρne]
  have hdist : dist ρ 0 < δ := by rw [Real.dist_eq, sub_zero]; exact hρδ
  have hfinal := hδ hρmem hdist
  rw [Real.dist_eq] at hfinal
  have heq := hces_eq ρ (hfpos ρ) hρne
  rw [heq]
  exact hfinal

/-- Displacement-productivity sign. When `σ < 1` (tasks are complements) a
    productivity gain on a single task PUSHES the aggregate weight toward the
    other task; when `σ > 1` (substitutes) the reverse holds. We encode this
    via the sign of `ρ = (σ-1)/σ` below. -/
noncomputable def sigmaToRho (σ : ℝ) : ℝ := (σ - 1) / σ

/-- THEOREM: `sigmaToRho σ = 0 ↔ σ = 1`. -/
theorem sigmaToRho_zero_iff {σ : ℝ} (hσ : σ ≠ 0) :
    sigmaToRho σ = 0 ↔ σ = 1 := by
  unfold sigmaToRho
  constructor
  · intro h
    have : σ - 1 = 0 := by
      have := (div_eq_zero_iff).mp h
      rcases this with h1 | h2
      · exact h1
      · exact absurd h2 hσ
    linarith
  · intro h; rw [h]; norm_num

/-- THEOREM (displacement effect sign, Acemoglu-Restrepo 2022):
    `ρ > 0 ↔ σ > 1`. This is the trichotomy that classifies whether a
    productivity shock to one task raises the labor share (`σ < 1`,
    complements) or lowers it (`σ > 1`, substitutes). -/
theorem sigmaToRho_pos_iff {σ : ℝ} (hσ : 0 < σ) :
    0 < sigmaToRho σ ↔ 1 < σ := by
  unfold sigmaToRho
  rw [div_pos_iff]
  constructor
  · rintro (⟨h1, _⟩ | ⟨h1, h2⟩)
    · linarith
    · linarith
  · intro h
    left
    exact ⟨by linarith, hσ⟩

/-- THEOREM (complements): `ρ < 0 ↔ σ < 1`. -/
theorem sigmaToRho_neg_iff {σ : ℝ} (hσ : 0 < σ) :
    sigmaToRho σ < 0 ↔ σ < 1 := by
  unfold sigmaToRho
  rw [div_neg_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · linarith
    · linarith
  · intro h
    right
    exact ⟨by linarith, hσ⟩

/-! ### Rung-1 #1: output ceiling as capital → ∞ under complementary tasks (σ < 1)

  ECONOMIC CLAIM (sharper than "capital cannot fully replace labor"): when
  `ρ < 0` (equivalently `σ < 1`, complements), holding labor `y2` fixed, no
  finite amount of capital `y1` can push aggregate output past the
  labor-determined ceiling `(1 - α) ^ (1/ρ) · y2`, and output rises
  monotonically toward that exact value as `y1 → ∞`. Capital is not merely
  "limited" in its ability to substitute for labor — the limiting value is
  pinned down exactly, and it is labor alone (via `y2` and the weight
  `1 - α`) that sets it. -/

/-- THEOREM: for `ρ < 0`, aggregate output is *strictly* below the
    labor-only ceiling `(1 - α) ^ (1/ρ) · y2` for every finite, positive
    level of capital `y1`. Proof: the inner CES sum strictly exceeds its
    `y1 → ∞` limit `(1 - α) · y2 ^ ρ` (since `α · y1 ^ ρ > 0`), and raising
    to the power `1/ρ < 0` reverses the inequality (`Real.rpow_lt_rpow_of_neg`),
    landing exactly on `(1 - α) ^ (1/ρ) · y2` after simplifying the compound
    rpow via `Real.mul_rpow` / `Real.rpow_mul`. -/
theorem ces_capital_output_ceiling_lt {ρ α y1 y2 : ℝ}
    (hρ : ρ < 0) (hα0 : 0 < α) (hα1 : α < 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    cesAggregate ρ α y1 y2 < (1 - α) ^ (1 / ρ) * y2 := by
  have hρne : ρ ≠ 0 := hρ.ne
  unfold cesAggregate
  have h1α : 0 < 1 - α := by linarith
  have hy2ρ : 0 < y2 ^ ρ := Real.rpow_pos_of_pos hy2 _
  have hy1ρ : 0 < y1 ^ ρ := Real.rpow_pos_of_pos hy1 _
  have hlabor_pos : 0 < (1 - α) * y2 ^ ρ := mul_pos h1α hy2ρ
  have hstrict : (1 - α) * y2 ^ ρ < α * y1 ^ ρ + (1 - α) * y2 ^ ρ := by
    have hcap_pos : 0 < α * y1 ^ ρ := mul_pos hα0 hy1ρ
    linarith
  have hzneg : (1 / ρ : ℝ) < 0 := div_neg_of_pos_of_neg one_pos hρ
  have hmain := Real.rpow_lt_rpow_of_neg hlabor_pos hstrict hzneg
  have hrw : ((1 - α) * y2 ^ ρ) ^ (1 / ρ) = (1 - α) ^ (1 / ρ) * y2 := by
    rw [Real.mul_rpow h1α.le hy2ρ.le]
    have hy2_outer : (y2 ^ ρ) ^ (1 / ρ) = y2 := by
      rw [← Real.rpow_mul hy2.le]
      have hmul : ρ * (1 / ρ) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    rw [hy2_outer]
  rw [hrw] at hmain
  exact hmain

/-- THEOREM: the ceiling in `ces_capital_output_ceiling_lt` is exactly
    attained in the limit — aggregate output tends to
    `(1 - α) ^ (1/ρ) · y2` as `y1 → ∞`, confirming the bound is sharp
    (not merely an upper estimate). Proof: `y1 ^ ρ → 0` since `ρ < 0`
    (`tendsto_rpow_neg_atTop`), so the inner sum tends to `(1-α) · y2 ^ ρ`,
    and raising to the (fixed, well-defined since the limit is positive)
    power `1/ρ` is continuous there (`Filter.Tendsto.rpow_const`). -/
theorem ces_capital_output_ceiling_tendsto {ρ α y2 : ℝ}
    (hρ : ρ < 0) (_hα0 : 0 < α) (hα1 : α < 1) (hy2 : 0 < y2) :
    Filter.Tendsto (fun y1 => cesAggregate ρ α y1 y2) Filter.atTop
      (nhds ((1 - α) ^ (1 / ρ) * y2)) := by
  have hρne : ρ ≠ 0 := hρ.ne
  have h1α : 0 < 1 - α := by linarith
  have hy2ρ : 0 < y2 ^ ρ := Real.rpow_pos_of_pos hy2 _
  have hlabor_pos : 0 < (1 - α) * y2 ^ ρ := mul_pos h1α hy2ρ
  have hcap_tendsto : Filter.Tendsto (fun y1 : ℝ => y1 ^ ρ) Filter.atTop (nhds 0) := by
    have hpos : (0 : ℝ) < -ρ := by linarith
    simpa using tendsto_rpow_neg_atTop hpos
  have hinner_tendsto : Filter.Tendsto
      (fun y1 : ℝ => α * y1 ^ ρ + (1 - α) * y2 ^ ρ) Filter.atTop
      (nhds ((1 - α) * y2 ^ ρ)) := by
    have h1 : Filter.Tendsto (fun y1 : ℝ => α * y1 ^ ρ) Filter.atTop (nhds 0) := by
      simpa using hcap_tendsto.const_mul α
    have h2 : Filter.Tendsto (fun _ : ℝ => (1 - α) * y2 ^ ρ) Filter.atTop
        (nhds ((1 - α) * y2 ^ ρ)) := tendsto_const_nhds
    simpa using h1.add h2
  have hfinal := hinner_tendsto.rpow_const (p := 1 / ρ) (Or.inl hlabor_pos.ne')
  have hrw : ((1 - α) * y2 ^ ρ) ^ (1 / ρ) = (1 - α) ^ (1 / ρ) * y2 := by
    rw [Real.mul_rpow h1α.le hy2ρ.le]
    have hy2_outer : (y2 ^ ρ) ^ (1 / ρ) = y2 := by
      rw [← Real.rpow_mul hy2.le]
      have hmul : ρ * (1 / ρ) = 1 := by field_simp
      rw [hmul, Real.rpow_one]
    rw [hy2_outer]
  rw [hrw] at hfinal
  unfold cesAggregate
  exact hfinal

/-- THEOREM (Rung-1 #1 headline, σ-parametrized): with complementary tasks
    (`0 < σ < 1`), aggregate output stays strictly below the labor-only
    ceiling `(1 - α) ^ (1/ρ) · y2` (`ρ = sigmaToRho σ`) for every finite
    capital level `y1 > 0`. This is the sharpened, quantitative form of
    "capital cannot fully replace labor". -/
theorem ces_sigma_lt_one_capital_ceiling {σ α y1 y2 : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) :
    cesAggregate (sigmaToRho σ) α y1 y2 < (1 - α) ^ (1 / sigmaToRho σ) * y2 :=
  ces_capital_output_ceiling_lt ((sigmaToRho_neg_iff hσ0).mpr hσ1) hα0 hα1 hy1 hy2

/-- THEOREM (Rung-1 #1 headline, sharpness): with complementary tasks
    (`0 < σ < 1`), aggregate output rises monotonically toward — but never
    reaches — the ceiling `(1 - α) ^ (1/ρ) · y2` as capital `y1 → ∞` with
    labor `y2` fixed. Labor, not capital, sets the long-run scale of
    output when tasks are complements. -/
theorem ces_sigma_lt_one_capital_ceiling_tendsto {σ α y2 : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hα0 : 0 < α) (hα1 : α < 1) (hy2 : 0 < y2) :
    Filter.Tendsto (fun y1 => cesAggregate (sigmaToRho σ) α y1 y2) Filter.atTop
      (nhds ((1 - α) ^ (1 / sigmaToRho σ) * y2)) :=
  ces_capital_output_ceiling_tendsto ((sigmaToRho_neg_iff hσ0).mpr hσ1) hα0 hα1 hy2



/-! ### Jensen-on-CES sandwich

  The Jensen-on-CES gap is the two-sided bound obtained by applying Jensen
  to the two concave ingredients of the CES aggregator: `log` (concave on
  `(0,∞)`, giving Cobb-Douglas ≤ CES for `ρ > 0`) and `x ↦ x^ρ` (concave on
  `[0,∞)` for `ρ ∈ [0,1]`, giving CES ≤ arithmetic mean). Together:
  Cobb-Douglas ≤ CES_ρ ≤ arithmetic mean for `0 < ρ ≤ 1`.
-/

/-- THEOREM (Jensen for `log`, two points): the weighted geometric mean is
    at most the weighted arithmetic mean. This is Jensen applied to the
    strictly concave `Real.log` on `(0,∞)` (`strictConcaveOn_log_Ioi`),
    in the two-point form used throughout this section. -/
theorem log_weighted_le_log_weighted_add {α y1 y2 : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    α * Real.log y1 + (1 - α) * Real.log y2
      ≤ Real.log (α * y1 + (1 - α) * y2) := by
  have h1α : 0 ≤ 1 - α := by linarith
  have hsum : α + (1 - α) = (1 : ℝ) := by ring
  have h := (StrictConcaveOn.concaveOn strictConcaveOn_log_Ioi).2
    (Set.mem_Ioi.mpr hy1) (Set.mem_Ioi.mpr hy2) hα0 h1α hsum
  simp only [smul_eq_mul] at h
  exact h

/-- THEOREM (Jensen-on-CES, lower bound): for `ρ > 0` the CES aggregate is
    at least the Cobb-Douglas (geometric) aggregate with the same weights,
    i.e. `log` of the CES aggregate dominates the weighted log mean.
    Proof: Jensen for `log` applied to the inner CES sum
    `α·y1^ρ + (1-α)·y2^ρ`, then divide by `ρ > 0`. -/
theorem log_cobb_le_log_ces {ρ α y1 y2 : ℝ}
    (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    α * Real.log y1 + (1 - α) * Real.log y2
      ≤ Real.log (cesAggregate ρ α y1 y2) := by
  have hSpos : 0 < α * y1 ^ ρ + (1 - α) * y2 ^ ρ := by
    have h1 : 0 < y1 ^ ρ := Real.rpow_pos_of_pos hy1 _
    have h2 : 0 < y2 ^ ρ := Real.rpow_pos_of_pos hy2 _
    rcases eq_or_lt_of_le hα1 with hαeq | hαlt
    · rw [hαeq]
      have h : (1 : ℝ) * y1 ^ ρ + (1 - 1) * y2 ^ ρ = y1 ^ ρ := by ring
      rw [h]; exact h1
    · rcases eq_or_lt_of_le hα0 with hα0' | hαpos
      · rw [← hα0']; simp; exact h2
      · have h1α : 0 < 1 - α := by linarith
        positivity
  have hjensen := log_weighted_le_log_weighted_add hα0 hα1
    (Real.rpow_pos_of_pos hy1 ρ) (Real.rpow_pos_of_pos hy2 ρ)
  have hlog1 : Real.log (y1 ^ ρ) = ρ * Real.log y1 := Real.log_rpow hy1 ρ
  have hlog2 : Real.log (y2 ^ ρ) = ρ * Real.log y2 := Real.log_rpow hy2 ρ
  rw [hlog1, hlog2] at hjensen
  have hlogces : Real.log (cesAggregate ρ α y1 y2)
      = (1 / ρ) * Real.log (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) := by
    unfold cesAggregate
    rw [Real.log_rpow hSpos]
  rw [hlogces]
  have hrew : α * Real.log y1 + (1 - α) * Real.log y2
      = (1 / ρ) * (α * (ρ * Real.log y1) + (1 - α) * (ρ * Real.log y2)) := by
    field_simp
  rw [hrew]
  exact mul_le_mul_of_nonneg_left hjensen (by positivity)

/-- THEOREM (Jensen-on-CES, upper bound): for `0 < ρ ≤ 1` the CES aggregate
    is at most the weighted arithmetic mean. Proof: Jensen for the concave
    power `x ↦ x^ρ` (`Real.concaveOn_rpow`) gives
    `α·y1^ρ + (1-α)·y2^ρ ≤ (α·y1 + (1-α)·y2)^ρ`; raising both sides to
    the positive power `1/ρ` yields the claim. At `ρ = 1` this is equality. -/
theorem ces_le_arith_mean {ρ α y1 y2 : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2) :
    cesAggregate ρ α y1 y2 ≤ α * y1 + (1 - α) * y2 := by
  have h1α : 0 ≤ 1 - α := by linarith
  have hsum : α + (1 - α) = (1 : ℝ) := by ring
  have hA : 0 ≤ α * y1 + (1 - α) * y2 := by positivity
  have hSnn : 0 ≤ α * y1 ^ ρ + (1 - α) * y2 ^ ρ :=
    ces_inner_nonneg hy1 hy2 hα0 hα1
  have hjensen := (Real.concaveOn_rpow hρ.le hρ1).2
    (Set.mem_Ici.mpr hy1) (Set.mem_Ici.mpr hy2) hα0 h1α hsum
  simp only [smul_eq_mul] at hjensen
  unfold cesAggregate
  have hle : (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ)
      ≤ ((α * y1 + (1 - α) * y2) ^ ρ) ^ (1 / ρ) :=
    Real.rpow_le_rpow hSnn hjensen (by positivity)
  have houter : ((α * y1 + (1 - α) * y2) ^ ρ) ^ (1 / ρ)
      = α * y1 + (1 - α) * y2 := by
    rw [← Real.rpow_mul hA]
    have hmul : ρ * (1 / ρ) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  rw [houter] at hle
  exact hle

/-- THEOREM (Jensen-on-CES, log upper bound): for `0 < ρ ≤ 1` the log of
    the CES aggregate is at most the log of the weighted arithmetic mean.
    This is the standalone log form of `ces_le_arith_mean`, extracted so
    welfare bridges can chain it without re-proving CES positivity. -/
theorem log_ces_le_log_arith_mean {ρ α y1 y2 : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) :
    Real.log (cesAggregate ρ α y1 y2) ≤ Real.log (α * y1 + (1 - α) * y2) := by
  have hcespos : 0 < cesAggregate ρ α y1 y2 := by
    unfold cesAggregate
    apply Real.rpow_pos_of_pos _ _
    rcases eq_or_lt_of_le hα1 with hαeq | hαlt
    · rw [hαeq]
      have h : (1 : ℝ) * y1 ^ ρ + (1 - 1) * y2 ^ ρ = y1 ^ ρ := by ring
      rw [h]; exact Real.rpow_pos_of_pos hy1 _
    · rcases eq_or_lt_of_le hα0 with hα0' | hαpos
      · rw [← hα0']; simp; exact Real.rpow_pos_of_pos hy2 _
      · positivity
  exact Real.log_le_log hcespos (ces_le_arith_mean hρ hρ1 hα0 hα1 hy1.le hy2.le)

/-- THEOREM (Jensen-on-CES gap bounds): the log Jensen gap
    `log CES - (α·log y1 + (1-α)·log y2)` is nonnegative and at most the
    arithmetic-mean log gap
    `log(arith) - (α·log y1 + (1-α)·log y2)`. The left bound is
    Cobb-Douglas ≤ CES; the right bound is CES ≤ arithmetic mean; together
    they pin the gap between the geometric and arithmetic means. -/
theorem ces_jensen_gap_bounds {ρ α y1 y2 : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) :
    0 ≤ Real.log (cesAggregate ρ α y1 y2) - (α * Real.log y1 + (1 - α) * Real.log y2)
      ∧ Real.log (cesAggregate ρ α y1 y2) - (α * Real.log y1 + (1 - α) * Real.log y2)
        ≤ Real.log (α * y1 + (1 - α) * y2) - (α * Real.log y1 + (1 - α) * Real.log y2) := by
  have hlow := log_cobb_le_log_ces hρ hα0 hα1 hy1 hy2
  have hup := log_ces_le_log_arith_mean hρ hρ1 hα0 hα1 hy1 hy2
  constructor <;> linarith

/-- THEOREM (Jensen-on-CES sandwich): for `0 < ρ ≤ 1`, Cobb-Douglas ≤ CES ≤
    arithmetic mean with the same weights. This is the discharged form of
    the former Jensen-on-CES conjecture: the Jensen gap
    `log CES - (α·log y1 + (1-α)·log y2) ≥ 0` and
    `arithmetic mean - CES ≥ 0` are both proved, so the gap is pinned
    between the geometric and arithmetic means. -/
theorem ces_jensen_sandwich {ρ α y1 y2 : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) :
    α * Real.log y1 + (1 - α) * Real.log y2 ≤ Real.log (cesAggregate ρ α y1 y2)
      ∧ Real.log (cesAggregate ρ α y1 y2) ≤ Real.log (α * y1 + (1 - α) * y2) :=
  ⟨log_cobb_le_log_ces hρ hα0 hα1 hy1 hy2,
    log_ces_le_log_arith_mean hρ hρ1 hα0 hα1 hy1 hy2⟩

/-- THEOREM (CES marginal product in task 1): for `y1, y2 > 0`, `ρ ≠ 0`,
    `α ∈ (0,1)`, the CES aggregator is differentiable in its first input
    with derivative `α · S^(1/ρ - 1) · y1^(ρ-1)`, where
    `S = α·y1^ρ + (1-α)·y2^ρ` is the inner CES sum. The factor
    `S^(1/ρ-1) = (cesAggregate)^(1-ρ)` is common to both marginals. -/
theorem hasDerivAt_ces_y1 {ρ α y1 y2 : ℝ}
    (hρ : ρ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    HasDerivAt (fun y => cesAggregate ρ α y y2)
      (α * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) * y1 ^ (ρ - 1)) y1 := by
  have hSpos : 0 < α * y1 ^ ρ + (1 - α) * y2 ^ ρ := by
    have h1 : 0 < y1 ^ ρ := Real.rpow_pos_of_pos hy1 _
    have h2 : 0 < y2 ^ ρ := Real.rpow_pos_of_pos hy2 _
    have h1α : 0 < 1 - α := by linarith
    positivity
  have hpow : HasDerivAt (fun y : ℝ => y ^ ρ) (ρ * y1 ^ (ρ - 1)) y1 :=
    Real.hasDerivAt_rpow_const (Or.inl hy1.ne')
  have hinner : HasDerivAt (fun y : ℝ => α * y ^ ρ + (1 - α) * y2 ^ ρ)
      (α * (ρ * y1 ^ (ρ - 1))) y1 := by
    have h := (hpow.const_mul α).add (hasDerivAt_const y1 ((1 - α) * y2 ^ ρ))
    convert h using 1 <;> ring
  have houter := hinner.rpow_const (p := 1 / ρ) (Or.inl hSpos.ne')
  have hval : α * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) * y1 ^ (ρ - 1)
      = α * (ρ * y1 ^ (ρ - 1)) * (1 / ρ)
        * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) := by
    have hρinv : ρ * (1 / ρ) = 1 := by field_simp
    have hrw : α * (ρ * y1 ^ (ρ - 1)) * (1 / ρ)
        * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1)
        = (α * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) * y1 ^ (ρ - 1))
          * (ρ * (1 / ρ)) := by ring
    rw [hρinv, mul_one] at hrw
    exact hrw.symm
  rw [show (fun y => cesAggregate ρ α y y2)
      = (fun y => (α * y ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ)) from rfl, hval]
  exact houter

/-- THEOREM (CES marginal product in task 2): symmetric to
    `hasDerivAt_ces_y1` in the second input. -/
theorem hasDerivAt_ces_y2 {ρ α y1 y2 : ℝ}
    (hρ : ρ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    HasDerivAt (fun y => cesAggregate ρ α y1 y)
      ((1 - α) * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) * y2 ^ (ρ - 1)) y2 := by
  have hSpos : 0 < α * y1 ^ ρ + (1 - α) * y2 ^ ρ := by
    have h1 : 0 < y1 ^ ρ := Real.rpow_pos_of_pos hy1 _
    have h2 : 0 < y2 ^ ρ := Real.rpow_pos_of_pos hy2 _
    have h1α : 0 < 1 - α := by linarith
    positivity
  have hpow : HasDerivAt (fun y : ℝ => y ^ ρ) (ρ * y2 ^ (ρ - 1)) y2 :=
    Real.hasDerivAt_rpow_const (Or.inl hy2.ne')
  have hinner : HasDerivAt (fun y : ℝ => α * y1 ^ ρ + (1 - α) * y ^ ρ)
      ((1 - α) * (ρ * y2 ^ (ρ - 1))) y2 := by
    have h := (hasDerivAt_const y2 (α * y1 ^ ρ)).add (hpow.const_mul (1 - α))
    convert h using 1 <;> ring
  have houter := hinner.rpow_const (p := 1 / ρ) (Or.inl hSpos.ne')
  have hval : (1 - α) * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) * y2 ^ (ρ - 1)
      = (1 - α) * (ρ * y2 ^ (ρ - 1)) * (1 / ρ)
        * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) := by
    have hρinv : ρ * (1 / ρ) = 1 := by field_simp
    have hrw : (1 - α) * (ρ * y2 ^ (ρ - 1)) * (1 / ρ)
        * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1)
        = ((1 - α) * (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) * y2 ^ (ρ - 1))
          * (ρ * (1 / ρ)) := by ring
    rw [hρinv, mul_one] at hrw
    exact hrw.symm
  rw [show (fun y => cesAggregate ρ α y1 y)
      = (fun y => (α * y1 ^ ρ + (1 - α) * y ^ ρ) ^ (1 / ρ)) from rfl, hval]
  exact houter

/-- THEOREM (MRS identity for CES, formerly absent): the marginal rate of
    substitution — the ratio of the two marginal products — is
      MRS = MU₁ / MU₂ = (α / (1-α)) · (y1 / y2)^(ρ-1).
    The common factor `S^(1/ρ-1)` (the scale term) cancels, leaving only
    the weight ratio and the input ratio raised to `ρ - 1 = -1/σ`.
    In σ-form: MRS = (α/(1-α)) · (y2/y1)^(1/σ), decreasing in the
    relative abundance of task 1 exactly when `σ > 0` gives `ρ - 1 < 0`. -/
theorem ces_mrs_eq {ρ α y1 y2 : ℝ}
    (hρ : ρ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    deriv (fun y => cesAggregate ρ α y y2) y1
        / deriv (fun y => cesAggregate ρ α y1 y) y2
      = (α / (1 - α)) * (y1 / y2) ^ (ρ - 1) := by
  rw [(hasDerivAt_ces_y1 hρ hα0 hα1 hy1 hy2).deriv,
      (hasDerivAt_ces_y2 hρ hα0 hα1 hy1 hy2).deriv]
  have hSpos : 0 < α * y1 ^ ρ + (1 - α) * y2 ^ ρ := by
    have h1 : 0 < y1 ^ ρ := Real.rpow_pos_of_pos hy1 _
    have h2 : 0 < y2 ^ ρ := Real.rpow_pos_of_pos hy2 _
    have h1α : 0 < 1 - α := by linarith
    positivity
  have hSpow_pos : 0 < (α * y1 ^ ρ + (1 - α) * y2 ^ ρ) ^ (1 / ρ - 1) :=
    Real.rpow_pos_of_pos hSpos _
  have hy1pow_pos : 0 < y1 ^ (ρ - 1) := Real.rpow_pos_of_pos hy1 _
  have hy2pow_pos : 0 < y2 ^ (ρ - 1) := Real.rpow_pos_of_pos hy2 _
  have h1α : (1 - α) ≠ 0 := by linarith
  have hdiv : (y1 / y2) ^ (ρ - 1) = y1 ^ (ρ - 1) / y2 ^ (ρ - 1) :=
    Real.div_rpow hy1.le hy2.le (ρ - 1)
  rw [hdiv]
  field_simp



/-- THEOREM (diminishing MRS for CES): if task 1 is more abundant than
    task 2 (`y2 < y1`) and `ρ < 1` (always true for `ρ = (σ-1)/σ`, `σ > 0`),
    then the MRS is strictly below the weight ratio `α/(1-α)`: the
    abundant task has the lower marginal product. This is diminishing
    marginal rate of substitution, the convexity-of-indifference-curves
    content of CES with `σ < ∞`. -/
theorem ces_mrs_lt_weight {ρ α y1 y2 : ℝ}
    (hρ : ρ ≠ 0) (hρ1 : ρ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hlt : y2 < y1) :
    deriv (fun y => cesAggregate ρ α y y2) y1
        / deriv (fun y => cesAggregate ρ α y1 y) y2
      < α / (1 - α) := by
  rw [ces_mrs_eq hρ hα0 hα1 hy1 hy2]
  have hbase : (1 : ℝ) < y1 / y2 := by
    rw [one_lt_div hy2]; exact hlt
  have hexp : ρ - 1 < 0 := by linarith
  have hpow_lt : (y1 / y2) ^ (ρ - 1) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hbase hexp
  have hwt_pos : (0 : ℝ) < α / (1 - α) := by positivity
  have hpow_pos : (0 : ℝ) < (y1 / y2) ^ (ρ - 1) := Real.rpow_pos_of_pos (by positivity) _
  calc (α / (1 - α)) * (y1 / y2) ^ (ρ - 1)
      < (α / (1 - α)) * 1 := mul_lt_mul_of_pos_left hpow_lt hwt_pos
    _ = α / (1 - α) := mul_one _



/-- THEOREM (MRS in σ-form): with `ρ = sigmaToRho σ`, `σ > 0`, `σ ≠ 1`,
    the MRS identity reads `MRS = (α/(1-α)) · (y2/y1)^(1/σ)`. This is the
    textbook CES marginal rate of substitution: the exponent `1/σ` is the
    inverse elasticity of substitution. Proof: `ρ - 1 = -1/σ`, and
    `(y1/y2)^(-1/σ) = (y2/y1)^(1/σ)` via `Real.rpow_neg` and `Real.div_rpow`. -/
theorem ces_mrs_sigma_eq {σ α y1 y2 : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≠ 1) (hα0 : 0 < α) (hα1 : α < 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    deriv (fun y => cesAggregate (sigmaToRho σ) α y y2) y1
        / deriv (fun y => cesAggregate (sigmaToRho σ) α y1 y) y2
      = (α / (1 - α)) * (y2 / y1) ^ (1 / σ) := by
  have hρ : sigmaToRho σ ≠ 0 := by
    unfold sigmaToRho
    exact div_ne_zero (by
      intro h; apply hσ1; linarith [sub_eq_zero.mp h]) hσ.ne'
  rw [ces_mrs_eq hρ hα0 hα1 hy1 hy2]
  have hexp : sigmaToRho σ - 1 = -(1 / σ) := by
    unfold sigmaToRho; field_simp; ring
  rw [hexp]
  have hnn : (0 : ℝ) ≤ y1 / y2 := by positivity
  rw [Real.rpow_neg hnn]
  congr 1
  rw [Real.div_rpow hy2.le hy1.le (1 / σ), Real.div_rpow hy1.le hy2.le (1 / σ), inv_div]



/-- THEOREM (MRS positivity): the CES marginal rate of substitution is
    strictly positive at interior weights and positive inputs. The scarcer
    task always has a positive shadow value; there is no corner where the
    MRS changes sign. -/
theorem ces_mrs_pos {ρ α y1 y2 : ℝ}
    (hρ : ρ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    0 < deriv (fun y => cesAggregate ρ α y y2) y1
        / deriv (fun y => cesAggregate ρ α y1 y) y2 := by
  rw [ces_mrs_eq hρ hα0 hα1 hy1 hy2]
  have h1α : (0 : ℝ) < 1 - α := by linarith
  have hw : (0 : ℝ) < α / (1 - α) := div_pos hα0 h1α
  have hpow : (0 : ℝ) < (y1 / y2) ^ (ρ - 1) :=
    Real.rpow_pos_of_pos (div_pos hy1 hy2) _
  exact mul_pos hw hpow

/-- THEOREM (MRS at equal inputs): when both tasks are at the same level
    `y1 = y2`, the MRS collapses to the weight ratio `α/(1-α)`, for every
    `ρ ≠ 0`. Symmetry pins the marginal trade-off exactly at the diagonal;
    any deviation from it is entirely the `(y1/y2)^(ρ-1)` factor. -/
theorem ces_mrs_eq_weight_of_input_eq {ρ α y1 : ℝ}
    (hρ : ρ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1) (hy1 : 0 < y1) :
    deriv (fun y => cesAggregate ρ α y y1) y1
        / deriv (fun y => cesAggregate ρ α y1 y) y1
      = α / (1 - α) := by
  rw [ces_mrs_eq hρ hα0 hα1 hy1 hy1]
  have h : (y1 / y1) ^ (ρ - 1) = (1 : ℝ) := by
    rw [div_self hy1.ne', Real.one_rpow]
  rw [h, mul_one]

/-- THEOREM (MRS above weight when task 1 is scarcer): mirror of
    `ces_mrs_lt_weight`. If task 1 is less abundant (`y1 < y2`) and `ρ < 1`,
    the MRS is strictly above the weight ratio `α/(1-α)`: the scarce task
    has the higher marginal product. Together with `ces_mrs_lt_weight`
    this says the MRS crosses the weight ratio exactly at `y1 = y2`. -/
theorem ces_mrs_gt_weight {ρ α y1 y2 : ℝ}
    (hρ : ρ ≠ 0) (hρ1 : ρ < 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hlt : y1 < y2) :
    α / (1 - α)
      < deriv (fun y => cesAggregate ρ α y y2) y1
        / deriv (fun y => cesAggregate ρ α y1 y) y2 := by
  rw [ces_mrs_eq hρ hα0 hα1 hy1 hy2]
  have hbase : y1 / y2 < 1 := by rw [div_lt_one hy2]; exact hlt
  have hbasepos : (0 : ℝ) < y1 / y2 := div_pos hy1 hy2
  have hexp : ρ - 1 < 0 := by linarith
  have hpow_gt : (1 : ℝ) < (y1 / y2) ^ (ρ - 1) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hbasepos hbase hexp
  have hwt_pos : (0 : ℝ) < α / (1 - α) := div_pos hα0 (by linarith)
  calc α / (1 - α) = (α / (1 - α)) * 1 := (mul_one _).symm
    _ < (α / (1 - α)) * (y1 / y2) ^ (ρ - 1) :=
        mul_lt_mul_of_pos_left hpow_gt hwt_pos

end Economy
