/-
  Economy.Welfare
  Welfare bounds for a representative-consumer log utility.

  ECONOMIC CLAIM: With log utility U = log C, welfare change equals log C' - log C.
  Under Cobb-Douglas task aggregation with competitive pricing, log C equals
  log Y minus a labor-leisure term. The key observation (Acemoglu-Restrepo 2022)
  is that welfare can FALL even when GDP rises: if labor share collapses faster
  than productivity rises, the representative worker's consumption share shrinks.

  SOURCES:
  * Acemoglu & Restrepo (2022), "Tasks, Automation, and the Rise in U.S. Wage
    Inequality", Econometrica 90(5): 1973–2016.
  * Acemoglu (2024), "The Simple Macroeconomics of AI", NBER w32487, §5.

  TIER: THEOREM for every result in this file, including the welfare-GDP gap
  decomposition (`welfare_gdp_gap`), the explicit welfare-can-fall witness
  (`welfare_can_fall_with_gdp_rise`), and the exact threshold
  (`welfare_falls_iff_consumption_falls`) — all kernel-checked. The header
  formerly listed a "CONJECTURE (sorry)" for a Jensen-on-CES gap; that note
  was stale — the corpus has zero sorries, and the Jensen-on-CES version is
  now formalized in `Economy.CES` (`ces_jensen_sandwich`) and bridged to
  welfare below (`jensen_gap_ces_welfare`).
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic
import Economy.CES

namespace Economy

open Real

/-- Log-utility welfare change, given baseline consumption C and new C'. -/
noncomputable def welfareDelta (C C' : ℝ) : ℝ := Real.log C' - Real.log C

/-- THEOREM (sign): welfare rises iff consumption rises (both positive). -/
theorem welfareDelta_pos_iff {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C') :
    0 < welfareDelta C C' ↔ C < C' := by
  unfold welfareDelta
  constructor
  · intro h
    have := Real.log_lt_log_iff hC hC' |>.mp (by linarith)
    exact this
  · intro h
    have : Real.log C < Real.log C' := (Real.log_lt_log_iff hC hC').mpr h
    linarith

/-- THEOREM (welfare falls iff consumption falls). -/
theorem welfareDelta_neg_iff {C C' : ℝ} (hC : 0 < C) (hC' : 0 < C') :
    welfareDelta C C' < 0 ↔ C' < C := by
  unfold welfareDelta
  constructor
  · intro h
    exact (Real.log_lt_log_iff hC' hC).mp (by linarith)
  · intro h
    have : Real.log C' < Real.log C := (Real.log_lt_log_iff hC' hC).mpr h
    linarith

/-- THEOREM (GDP-welfare gap): if consumption is a fraction `λ ∈ (0,1]` of
    output, and output grows from Y to Y' while the labor share drops from
    λ to λ', welfare change equals log(λ'/λ) + log(Y'/Y). If the first term
    is sufficiently negative, welfare falls even when Y' > Y.

    This is the formal statement of the Acemoglu-Restrepo welfare-GDP gap:
    productivity gains and welfare gains can diverge. -/
theorem welfare_gdp_gap {Y Y' lam lam' : ℝ}
    (hY : 0 < Y) (hY' : 0 < Y') (hlam : 0 < lam) (hlamp : 0 < lam') :
    welfareDelta (lam * Y) (lam' * Y') =
      (Real.log lam' - Real.log lam) + (Real.log Y' - Real.log Y) := by
  unfold welfareDelta
  have h1 : Real.log (lam' * Y') = Real.log lam' + Real.log Y' :=
    Real.log_mul (ne_of_gt hlamp) (ne_of_gt hY')
  have h2 : Real.log (lam * Y) = Real.log lam + Real.log Y :=
    Real.log_mul (ne_of_gt hlam) (ne_of_gt hY)
  rw [h1, h2]; ring

/-- THEOREM (welfare can fall when GDP rises): explicit witness. If the
    labor share falls by a factor `λ'/λ = 1/2` and GDP rises by `Y'/Y = 1.1`,
    welfare falls because `log(1.1) + log(1/2) = log(0.55) < 0`. -/
theorem welfare_can_fall_with_gdp_rise :
    ∃ (Y Y' lam lam' : ℝ), 0 < Y ∧ 0 < Y' ∧ 0 < lam ∧ 0 < lam'
      ∧ Y < Y' ∧ welfareDelta (lam * Y) (lam' * Y') < 0 := by
  refine ⟨1, (11 : ℝ) / 10, 1, (1 : ℝ) / 2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · -- welfareDelta (1 * 1) (1/2 * 11/10) = log(11/20) - log(1) = log(11/20) < 0
    unfold welfareDelta
    have h1 : (1 : ℝ) * 1 = 1 := by ring
    have h2 : ((1 : ℝ) / 2) * (11 / 10) = 11 / 20 := by ring
    rw [h1, h2, Real.log_one]
    have : (11 : ℝ) / 20 < 1 := by norm_num
    have hpos : (0 : ℝ) < 11 / 20 := by norm_num
    have := Real.log_neg hpos this
    linarith

/-- THEOREM (welfare additivity): welfare changes compose additively. -/
theorem welfareDelta_trans (C1 C2 C3 : ℝ) :
    welfareDelta C1 C2 + welfareDelta C2 C3 = welfareDelta C1 C3 := by
  unfold welfareDelta; ring

/-- THEOREM (welfare-GDP threshold): welfare falls even when GDP rises if and
    only if the labor-share drop outweighs the productivity gain, i.e.,
    λ' * Y' < λ * Y. This is the universal version of `welfare_can_fall_with_gdp_rise`:
    for EVERY pair of (Y, Y') with Y < Y' and EVERY labor share pair, the sign
    of welfare change is determined by whether consumption rises or falls.

    Equivalently: welfare falls iff the labor share ratio λ'/λ < Y/Y',
    i.e., the relative labor share decline exceeds the relative productivity gain. -/
theorem welfare_falls_iff_consumption_falls {Y Y' lam lam' : ℝ}
    (hY : 0 < Y) (hY' : 0 < Y') (hlam : 0 < lam) (hlamp : 0 < lam') :
    welfareDelta (lam * Y) (lam' * Y') < 0 ↔ lam' * Y' < lam * Y := by
  have hC : 0 < lam * Y := mul_pos hlam hY
  have hC' : 0 < lam' * Y' := mul_pos hlamp hY'
  exact welfareDelta_neg_iff hC hC'

/-- THEOREM (labor-share-drop threshold, Acemoglu-Restrepo framing):
    When GDP rises (Y' > Y), welfare still falls iff the relative labor share
    drop exceeds the relative productivity gain:
      λ'/λ < Y/Y'.
    This gives the exact threshold at which displacement outweighs growth. -/
theorem welfare_falls_of_gdp_rise_iff {Y Y' lam lam' : ℝ}
    (hY : 0 < Y) (hY' : 0 < Y') (hlam : 0 < lam) (hlamp : 0 < lam')
    (_hgdp : Y < Y') :
    welfareDelta (lam * Y) (lam' * Y') < 0 ↔ lam' * Y' < lam * Y := by
  exact welfare_falls_iff_consumption_falls hY hY' hlam hlamp


/-- THEOREM (CES × Welfare bridge): under homogeneous CES scaling of both
task inputs by `sc > 0` with an unchanged labor share, log welfare rises by
exactly `log sc`. Composes `cesAggregate_homogeneous` with `welfare_gdp_gap`:
productivity scaling passes through to welfare one-for-one in logs when the
labor share does not move. -/
theorem ces_scaling_welfare_eq_log {ρ α y1 y2 lam sc : ℝ}
    (hρ : ρ ≠ 0) (hy1 : 0 ≤ y1) (hy2 : 0 ≤ y2)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hlam : 0 < lam) (hsc : 0 < sc)
    (hY : 0 < cesAggregate ρ α y1 y2) :
    welfareDelta (lam * cesAggregate ρ α y1 y2)
      (lam * cesAggregate ρ α (sc * y1) (sc * y2)) = Real.log sc := by
  rw [cesAggregate_homogeneous hρ hy1 hy2 hα0 hα1 hsc]
  rw [welfare_gdp_gap hY (mul_pos hsc hY) hlam hlam]
  have hscY : Real.log (sc * cesAggregate ρ α y1 y2)
      = Real.log sc + Real.log (cesAggregate ρ α y1 y2) :=
    Real.log_mul (ne_of_gt hsc) (ne_of_gt hY)
  rw [hscY]; ring



/-- THEOREM (Jensen gap on CES welfare): for `ρ > 0`, the log welfare gain
    from the CES aggregate over the Cobb-Douglas baseline is exactly the
    Jensen gap `log CES - (α·log y1 + (1-α)·log y2)`, and it is
    nonnegative. Economically: CES aggregation with `ρ > 0` (substitutes)
    yields weakly higher log output than Cobb-Douglas at the same inputs,
    so a representative consumer with log utility cannot lose from the
    CES form of aggregation at fixed inputs. -/
theorem jensen_gap_ces_welfare {ρ α y1 y2 : ℝ}
    (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    0 ≤ Real.log (cesAggregate ρ α y1 y2)
        - (α * Real.log y1 + (1 - α) * Real.log y2) := by
  have h := log_cobb_le_log_ces hρ hα0 hα1 hy1 hy2
  linarith

/-- THEOREM (expected log welfare ≤ log expected CES output): the two-point
    Jensen statement for log welfare. If consumption is `y1` with weight
    `α` and `y2` with weight `1-α`, expected log welfare
    `α·log y1 + (1-α)·log y2` is at most log of the arithmetic-mean
    consumption, with equality only when `y1 = y2`. This is the welfare
    face of `log_weighted_le_log_weighted_add`, and it bounds the CES
    case above by `ces_le_arith_mean` (Jensen sandwich). -/
theorem welfare_jensen_log {α y1 y2 : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    α * Real.log y1 + (1 - α) * Real.log y2
      ≤ Real.log (α * y1 + (1 - α) * y2) :=
  log_weighted_le_log_weighted_add hα0 hα1 hy1 hy2



/-- THEOREM (CES welfare gap = Jensen gap, Cobb-Douglas baseline): the log
    welfare change from moving consumption from the Cobb-Douglas aggregate
    `y1^α · y2^(1-α)` to the CES aggregate at the same inputs is exactly
    the Jensen gap `log CES - (α·log y1 + (1-α)·log y2)`. This is the
    welfareDelta form of `log_cobb_le_log_ces`: the Cobb-Douglas output is
    the consumption level whose log is the weighted log mean. -/
theorem ces_welfare_gap_eq {ρ α y1 y2 : ℝ}
    (_hρ : 0 < ρ) (_hα0 : 0 ≤ α) (_hα1 : α ≤ 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    welfareDelta (y1 ^ α * y2 ^ (1 - α)) (cesAggregate ρ α y1 y2)
      = Real.log (cesAggregate ρ α y1 y2)
        - (α * Real.log y1 + (1 - α) * Real.log y2) := by
  unfold welfareDelta
  have h1 : (0 : ℝ) < y1 ^ α := Real.rpow_pos_of_pos hy1 _
  have h2 : (0 : ℝ) < y2 ^ (1 - α) := Real.rpow_pos_of_pos hy2 _
  have hlogcd : Real.log (y1 ^ α * y2 ^ (1 - α))
      = α * Real.log y1 + (1 - α) * Real.log y2 := by
    rw [Real.log_mul h1.ne' h2.ne', Real.log_rpow hy1 α, Real.log_rpow hy2 (1 - α)]
  rw [hlogcd]

/-- THEOREM (CES welfare gain over Cobb-Douglas is nonnegative): at fixed
    inputs with `ρ > 0`, moving aggregation from Cobb-Douglas to CES cannot
    lower log welfare. This is `jensen_gap_ces_welfare` in welfareDelta
    form, chained through `ces_welfare_gap_eq` with no side condition
    beyond the inputs being positive. -/
theorem ces_welfareDelta_cd_nonneg {ρ α y1 y2 : ℝ}
    (hρ : 0 < ρ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hy1 : 0 < y1) (hy2 : 0 < y2) :
    0 ≤ welfareDelta (y1 ^ α * y2 ^ (1 - α)) (cesAggregate ρ α y1 y2) := by
  rw [ces_welfare_gap_eq hρ hα0 hα1 hy1 hy2]
  exact jensen_gap_ces_welfare hρ hα0 hα1 hy1 hy2

/-- THEOREM (CES welfare gain is bounded by the arithmetic-mean gain): the
    welfareDelta from the Cobb-Douglas baseline to CES is at most the
    welfareDelta from the same baseline to the weighted arithmetic mean,
    for `0 < ρ ≤ 1`. The Jensen gap is pinned above by the arithmetic
    mean gap, so no CES aggregation can outrun perfect linear pooling at
    fixed inputs. -/
theorem ces_welfareDelta_cd_le_arith {ρ α y1 y2 : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) :
    welfareDelta (y1 ^ α * y2 ^ (1 - α)) (cesAggregate ρ α y1 y2)
      ≤ welfareDelta (y1 ^ α * y2 ^ (1 - α)) (α * y1 + (1 - α) * y2) := by
  have hup := log_ces_le_log_arith_mean hρ hρ1 hα0 hα1 hy1 hy2
  unfold welfareDelta
  have h1 : (0 : ℝ) < y1 ^ α := Real.rpow_pos_of_pos hy1 _
  have h2 : (0 : ℝ) < y2 ^ (1 - α) := Real.rpow_pos_of_pos hy2 _
  have hlogcd : Real.log (y1 ^ α * y2 ^ (1 - α))
      = α * Real.log y1 + (1 - α) * Real.log y2 := by
    rw [Real.log_mul h1.ne' h2.ne', Real.log_rpow hy1 α, Real.log_rpow hy2 (1 - α)]
  rw [hlogcd]
  linarith

/-- THEOREM (CES scaling welfare, positivity discharged): the unconditional
    form of `ces_scaling_welfare_eq_log`. With interior weights and
    strictly positive inputs, CES positivity is proved rather than assumed
    as `hY`, so homogeneous scaling by `sc > 0` at an unchanged labor
    share raises log welfare by exactly `log sc` with no extra hypothesis. -/
theorem ces_scaling_welfare_eq_log_of_pos {ρ α y1 y2 lam sc : ℝ}
    (hρ : ρ ≠ 0) (hα0 : 0 < α) (hα1 : α < 1)
    (hy1 : 0 < y1) (hy2 : 0 < y2) (hlam : 0 < lam) (hsc : 0 < sc) :
    welfareDelta (lam * cesAggregate ρ α y1 y2)
      (lam * cesAggregate ρ α (sc * y1) (sc * y2)) = Real.log sc := by
  have hY : 0 < cesAggregate ρ α y1 y2 := by
    unfold cesAggregate
    apply Real.rpow_pos_of_pos _ _
    have h1 : 0 < y1 ^ ρ := Real.rpow_pos_of_pos hy1 _
    have h2 : 0 < y2 ^ ρ := Real.rpow_pos_of_pos hy2 _
    have h1α : 0 < 1 - α := by linarith
    positivity
  exact ces_scaling_welfare_eq_log hρ hy1.le hy2.le hα0.le hα1.le hlam hsc hY

end Economy
