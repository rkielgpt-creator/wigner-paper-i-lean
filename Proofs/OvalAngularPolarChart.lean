module
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section

/-! Analytic angular coordinates and coverage of the normalized frontier
near the ray with angle π. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology

/-- At a negative real point the argument of the opposite vector stays
away from its cut. -/
def angularPolarAngle (z : ℂ) : ℝ := π + (-z).arg

theorem angularPolarAngle_analytic {d : ℝ} (hd : 0 < d) :
    AnalyticAt ℝ angularPolarAngle (-(d : ℂ)) ∧ angularPolarAngle (-(d : ℂ)) = π := by
  have hcut : -(-(d : ℂ)) ∈ Complex.slitPlane := by
    rw [neg_neg,Complex.mem_slitPlane_iff]
    exact Or.inl hd
  have hl : AnalyticAt ℂ (fun z : ℂ => Complex.log (-z)) (-(d : ℂ)) :=
    analyticAt_id.fun_neg.clog hcut
  have hr : AnalyticAt ℝ (fun z : ℂ => Complex.log (-z)) (-(d : ℂ)) :=
    hl.restrictScalars
  constructor
  · unfold angularPolarAngle
    simp only [← Complex.log_im]
    exact analyticAt_const.fun_add ((Complex.imCLM.analyticAt _).fun_comp hr)
  · simp [angularPolarAngle,Complex.arg_ofReal_of_nonneg hd.le]

private lemma angular_circle_pi_add (r u : ℝ) :
    circleMap 0 r (π+u) = -circleMap 0 r u := by
  simp only [circleMap_zero,Complex.ofReal_add,add_mul,Complex.exp_add,
    Complex.exp_pi_mul_I,neg_one_mul,mul_neg]

theorem angularPolarAngle_circle (z : ℂ) :
    circleMap 0 ‖z‖ (angularPolarAngle z) = z := by
  rw [angularPolarAngle,angular_circle_pi_add,← norm_neg z,circleMap_zero_norm_arg,neg_neg]

private lemma angularPolarAngle_left {r u : ℝ} (hr : 0 < r) (hu : u ∈ Ioo 0 (π+π)) :
    angularPolarAngle (circleMap 0 r u) = u := by
  have hc : -circleMap 0 r u = circleMap 0 r (u-π) := by
    rw [← neg_inj,neg_neg,← angular_circle_pi_add,add_sub_cancel]
  have h : ((↑(u-π) : ℂ) * Complex.I).im = u-π := by simp
  rw [angularPolarAngle,hc,circleMap_zero,Complex.arg_ofReal_mul hr,
    ← Complex.log_im,Complex.log_exp (by rw [h]; linarith [hu.1])
      (by rw [h]; linarith [hu.2]),h]
  abel

variable {K : Set ℂ} {r : ℝ → ℝ}

private lemma angularPolarAngle_radius
    (hm : ∀ t x : ℝ, 0 < x → (circleMap 0 x t ∈ K ↔ x ≤ r t))
    {z : ℂ} (hp : 0 < ‖z‖) (hc : ContinuousAt (r ∘ angularPolarAngle) z)
    (hz : z ∈ frontier K) : ‖z‖ = r (angularPolarAngle z) := by
  have criterion (w : ℂ) (hw : 0 < ‖w‖) : w ∈ K ↔ ‖w‖ ≤ r (angularPolarAngle w) := by
    simpa only [angularPolarAngle_circle] using hm (angularPolarAngle w) ‖w‖ hw
  have hpos := continuous_norm.continuousAt.tendsto.eventually (lt_mem_nhds hp)
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    have hlt := hc.eventually_lt continuous_norm.continuousAt h
    obtain ⟨w,hw,hp',h'⟩ := ((mem_closure_iff_frequently.mp hz.1).and_eventually
      (hpos.and hlt)).exists
    exact (not_le_of_gt h') ((criterion w hp').mp hw)
  · apply le_of_not_gt
    intro h
    apply hz.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hpos,continuous_norm.continuousAt.eventually_lt hc h] with w hw hw'
    exact (criterion w hw).mpr hw'.le

/-- The endpoint map and the analytic angle are local inverses on the
frontier. Continuity of the radial profile near π follows from analyticity. -/
theorem angular_polar_chart
    (hm : ∀ t x : ℝ, 0 < x → (circleMap 0 x t ∈ K ↔ x ≤ r t))
    (hr : AnalyticAt ℝ r π) (hd : 0 < r π) :
    (∀ᶠ u in 𝓝 π, angularPolarAngle (circleMap 0 (r u) u) = u) ∧
    (∀ᶠ z in 𝓝[frontier K] (-(r π : ℂ)),
      circleMap 0 (r (angularPolarAngle z)) (angularPolarAngle z) = z) := by
  obtain ⟨ha,he⟩ := angularPolarAngle_analytic hd
  have hR : AnalyticAt ℝ (r ∘ angularPolarAngle) (-(r π : ℂ)) :=
    AnalyticAt.comp (by rw [he]; exact hr) ha
  have hpos : 0 < ‖-(r π : ℂ)‖ := by
    rw [norm_neg,Complex.norm_of_nonneg hd.le]
    exact hd
  constructor
  · filter_upwards [hr.continuousAt.tendsto.eventually (lt_mem_nhds hd),
      Ioo_mem_nhds pi_pos (lt_add_of_pos_right π pi_pos)] with u hu hu'
    exact angularPolarAngle_left hu hu'
  · rw [eventually_nhdsWithin_iff]
    filter_upwards [hR.eventually_analyticAt,
      continuous_norm.continuousAt.tendsto.eventually (lt_mem_nhds hpos)] with z hz hp hz'
    rw [← angularPolarAngle_radius hm hp hz.continuousAt hz',angularPolarAngle_circle]

#print axioms angularPolarAngle_analytic
#print axioms angularPolarAngle_circle
#print axioms angular_polar_chart
end Wigner.Oval
end
