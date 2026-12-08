/-
  Economy.Sensitivity
  Partial-monotonicity lemmas — how the structural bound reacts to each
  parameter individually. Useful for scenario analysis and for anchoring
  empirical claims in the literature.

  TIER: THEOREM for all results in this file.
-/
import Economy.Productivity
import Economy.GDP
import Mathlib.Tactic

namespace Economy

/-- THEOREM: ΔTFP is monotone in cost savings (with the other parameters fixed).
    The missing third leg of the partial-monotonicity triangle: exposure
    monotonicity (`Productivity.deltaTFP_mono_exposure`) and friction
    antitonicity (`Productivity.deltaTFP_antitone_friction`) were proved in
    `Productivity`; cost-savings monotonicity was not. Economically: a bigger
    average cost reduction on exposed tasks cannot lower the realized gain. -/
theorem deltaTFP_mono_costSavings {p q : TFPParams}
    (h_same_exp : p.exposure = q.exposure)
    (h_same_fric : p.friction = q.friction)
    (h_cost : p.costSavings ≤ q.costSavings) :
    deltaTFP p ≤ deltaTFP q := by
  unfold deltaTFP
  rw [h_same_exp, h_same_fric]
  have he : 0 ≤ q.exposure := q.exposure_nonneg
  have h1f : 0 ≤ 1 - q.friction := by linarith [q.fric_le_one]
  have hef : 0 ≤ q.exposure * (1 - q.friction) := mul_nonneg he h1f
  nlinarith

/-- THEOREM: the TFP gain is bounded above by 1 (100%). Hard ceiling. -/
theorem deltaTFP_le_one (p : TFPParams) : deltaTFP p ≤ 1 := by
  have hbound : deltaTFP p ≤ p.exposure * p.costSavings := tfp_bound p
  have hxc : p.exposure * p.costSavings ≤ 1 := by
    have hx1 := p.exposure_le_one
    have hc1 := p.cost_le_one
    have hx0 := p.exposure_nonneg
    have hc0 := p.cost_nonneg
    nlinarith
  linarith

end Economy
