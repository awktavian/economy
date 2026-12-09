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

/-- THEOREM: GDP delta is monotone in cost savings (all else equal).
    The GDP-level lift of deltaTFP_mono_costSavings above: a bigger
    average cost reduction on exposed tasks cannot lower the first-order
    GDP change when exposure, friction, labor flows and labor share are
    held fixed. GDP had gdpDelta_mono_exposure and
    gdpDelta_mono_reinstatement but no cost-savings edge. -/
theorem gdpDelta_mono_costSavings {g h : GDPParams}
    (h_same_exp : g.tfp.exposure = h.tfp.exposure)
    (h_same_fric : g.tfp.friction = h.tfp.friction)
    (h_cost : g.tfp.costSavings ≤ h.tfp.costSavings)
    (h_same_labor : g.labor = h.labor)
    (h_same_ls : g.laborShare = h.laborShare) :
    gdpDelta g ≤ gdpDelta h := by
  unfold gdpDelta
  have hT : deltaTFP g.tfp ≤ deltaTFP h.tfp :=
    deltaTFP_mono_costSavings h_same_exp h_same_fric h_cost
  rw [h_same_labor, h_same_ls]
  linarith

/-- THEOREM: GDP delta is antitone in friction (all else equal).
    The GDP-level lift of Productivity.deltaTFP_antitone_friction:
    more implementation friction cannot raise the first-order GDP change
    when exposure, cost savings, labor flows and labor share are fixed. -/
theorem gdpDelta_antitone_friction {g h : GDPParams}
    (h_same_exp : g.tfp.exposure = h.tfp.exposure)
    (h_same_cost : g.tfp.costSavings = h.tfp.costSavings)
    (h_fric : g.tfp.friction ≤ h.tfp.friction)
    (h_same_labor : g.labor = h.labor)
    (h_same_ls : g.laborShare = h.laborShare) :
    gdpDelta h ≤ gdpDelta g := by
  unfold gdpDelta
  have hT : deltaTFP h.tfp ≤ deltaTFP g.tfp :=
    deltaTFP_antitone_friction h_same_exp h_same_cost h_fric
  rw [h_same_labor, h_same_ls]
  linarith

/-- THEOREM: GDP delta is antitone in displacement (all else equal).
    The GDP-level lift of LaborMarket.employmentDelta_antitone_disp:
    more displacement cannot raise the first-order GDP change when the
    TFP block, reinstatement and labor share are held fixed. GDP had
    gdpDelta_mono_reinstatement but no displacement edge. -/
theorem gdpDelta_antitone_displacement {g h : GDPParams}
    (h_same_tfp : g.tfp = h.tfp)
    (h_rein : g.labor.reinstatement = h.labor.reinstatement)
    (h_disp : g.labor.displacement ≤ h.labor.displacement)
    (h_same_ls : g.laborShare = h.laborShare) :
    gdpDelta h ≤ gdpDelta g := by
  unfold gdpDelta
  have hE : employmentDelta h.labor ≤ employmentDelta g.labor :=
    employmentDelta_antitone_disp h_rein h_disp
  have hls : 0 ≤ h.laborShare := h.ls_nonneg
  rw [h_same_tfp, h_same_ls]
  nlinarith [hE, hls]

/-- THEOREM: GDP delta is monotone in labor share when the employment
    block is non-negative (all else equal). A larger labor share
    amplifies a non-negative net employment change, so it cannot lower
    the first-order GDP change when the TFP block and labor flows are
    held fixed. -/
theorem gdpDelta_mono_laborShare {g h : GDPParams}
    (h_same_tfp : g.tfp = h.tfp)
    (h_same_labor : g.labor = h.labor)
    (h_ls : g.laborShare ≤ h.laborShare)
    (h_emp : 0 ≤ employmentDelta g.labor) :
    gdpDelta g ≤ gdpDelta h := by
  unfold gdpDelta
  have h_emp' : 0 ≤ employmentDelta h.labor := by rwa [← h_same_labor]
  rw [h_same_tfp, h_same_labor]
  nlinarith [mul_le_mul_of_nonneg_right h_ls h_emp']

/-- THEOREM: GDP delta is antitone in labor share when the employment
    block is non-positive (all else equal). A larger labor share
    amplifies a net employment decline, so more labor share cannot
    raise the first-order GDP change when the TFP block and labor
    flows are held fixed. -/
theorem gdpDelta_antitone_laborShare {g h : GDPParams}
    (h_same_tfp : g.tfp = h.tfp)
    (h_same_labor : g.labor = h.labor)
    (h_ls : g.laborShare ≤ h.laborShare)
    (h_emp : employmentDelta g.labor ≤ 0) :
    gdpDelta h ≤ gdpDelta g := by
  unfold gdpDelta
  have h_emp' : employmentDelta h.labor ≤ 0 := by rwa [← h_same_labor]
  rw [h_same_tfp, h_same_labor]
  nlinarith [mul_le_mul_of_nonpos_right h_ls h_emp']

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
