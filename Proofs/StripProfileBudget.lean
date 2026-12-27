module
public import StripProfilePerturb
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

@[expose] public section

/-! Section 8. The diagonal product for the two-mode tests, uniformly
over a shrinking ball of admissible profiles. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set Filter Topology Metric MeasureTheory Wigner.Strip.Generic Wigner.Fock Wigner.Strip.Chord
open scoped Pointwise NNReal
variable {s : ℝ} {symm boundary : Prop}

private theorem area_le_radius (Q : TestMask) {x : ℝ} (hx : 0 ≤ x) (hr : ∀ t, Q.r t ≤ x) :
    √(volume.real Q.K / (2*π)) ≤ x := by
  have hsub : Q.K ⊆ closedBall 0 x := by
    intro z hz
    rw [mem_closedBall,dist_zero_right]
    by_cases hz0 : z = 0
    · simpa [hz0] using hx
    · have hc : circleMap 0 ‖z‖ z.arg ∈ Q.K := by rwa [circleMap_zero_norm_arg]
      exact ((Q.radial.2 z.arg ‖z‖ (norm_pos_iff.mpr hz0)).mp hc).trans (hr z.arg)
  have hv := measureReal_mono (μ := volume) hsub measure_closedBall_lt_top.ne
  rw [Measure.real,Measure.real,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hx,ENNReal.coe_toReal,NNReal.coe_real_pi] at hv
  apply Real.sqrt_le_iff.mpr
  refine ⟨hx,(div_le_iff₀ (by positivity)).mpr ?_⟩
  change (volume Q.K).toReal ≤ _
  nlinarith only [hv,mul_nonneg pi_pos.le (sq_nonneg x)]

theorem physical_vacuum_loss (Q : StripProfile s symm boundary) (hs : 0 < s)
    {R : ℝ} (hR : 0 < R) {a : ℝ} (ha : a ≤ 1) :
    1 - ((Q.physicalMask hs hR).entry 0).re ≤ exp (-a * Q.minRadius^2 * R^2) := by
  let X := Q.physicalMask hs hR
  have hp : Function.Periodic X.r (2*π) := fun t => by
    change R * (Q.F ↑(t+2*π)).re = R * (Q.F t).re
    exact congrArg (R * ·) (generic_trace_periodic hs Q.periodic t)
  let E := exp (-a * Q.minRadius^2 * R^2)
  change 1 - (∫ z in X.K, cross 1 z 0 0).re ≤ E
  rw [X.radial.vacuum_loss_angular_mean X.compact X.continuous hp,angularMean,
    div_le_iff₀ two_pi_pos]
  have he : E*(2*π) = ∫ _t in (0:ℝ)..2*π, E := by
    rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_comm]
  rw [he]
  apply intervalIntegral.integral_mono_on two_pi_pos.le
    ((((X.continuous.pow 2).neg).rexp).intervalIntegrable _ _) intervalIntegrable_const
  intro t _
  have hr := pow_le_pow_left₀ (Q.minRadius_pos hs).le
    ((Q.minRadius_least hs).2 (mem_range_self t)) 2
  have hm := mul_le_of_le_one_left (sq_nonneg Q.minRadius) ha
  have h := mul_le_mul_of_nonneg_right (hm.trans hr) (sq_nonneg R)
  apply exp_le_exp.mpr
  change -(R*(Q.F t).re)^2 ≤ _
  nlinarith only [h]

/-- The shift uses the new minimum radius. The estimate charges a constant
factor for the change in the exponent, uniformly in the perturbation. -/
theorem physical_budget (P : StripProfile s symm boundary) (hs : 0 < s) :
    ∃ D : ℝ, 0 < D ∧ ∀ {a R : ℝ} (hR : 0 < R), 0 ≤ a → a ≤ 1 → 1 ≤ R →
      1 ≤ R^2 * P.minRadius^2 → ∀ Q : StripProfile s symm boundary,
      dist P Q ≤ (R^2 * P.minRadius^2)⁻¹ →
      (Q.physicalMask hs hR).budget (exp (-a * Q.minRadius^2 * R^2)) ≤
        D * (R^2 * P.minRadius^2) * exp (-a * (R^2 * P.minRadius^2)) := by
  let m := P.minRadius
  have hm : 0 < m := P.minRadius_pos hs
  obtain ⟨M,hM⟩ := P.bounded
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simpa using hs))
  refine ⟨2 * exp (2/m) * (2 + (1+M)/m^2),by positivity,?_⟩
  intro a R hR ha ha1 hR1 hL Q hQ
  let L := R^2 * m^2
  let E := exp (-a * Q.minRadius^2 * R^2)
  let X := Q.physicalMask hs hR
  have hL0 : 0 < L := by unfold L; positivity
  have hE : E ≤ 1 := exp_le_one_iff.mpr (by
    rw [neg_mul,neg_mul]; exact neg_nonpos.mpr (by positivity))
  have hmin : m - Q.minRadius ≤ L⁻¹ := (P.minRadius_sub_le Q hs).trans hQ
  have hsquare : m^2 - Q.minRadius^2 ≤ 2*m * L⁻¹ := by
    nlinarith only [mul_le_mul_of_nonneg_left hmin hm.le,sq_nonneg (m-Q.minRadius)]
  have hsub : L - Q.minRadius^2 * R^2 ≤ 2/m := by
    calc
      _ = (m^2 - Q.minRadius^2) * R^2 := by unfold L; ring
      _ ≤ 2*m * L⁻¹ * R^2 := mul_le_mul_of_nonneg_right hsquare (sq_nonneg _)
      _ = 2/m := by unfold L; field_simp
  have hE' : E ≤ exp (2/m) * exp (-a*L) := by
    rw [← exp_add]
    refine exp_le_exp.mpr ?_
    linarith only [mul_le_mul_of_nonneg_left hsub ha,
      mul_le_of_le_one_left (show 0 ≤ 2/m by positivity) ha1]
  have harea : √(volume.real X.K / (2*π)) ≤ R*(1+M) := by
    apply area_le_radius X (by positivity)
    intro t
    refine mul_le_mul_of_nonneg_left ?_ hR.le
    have hz : |(t:ℂ).im| < s := by simpa using hs
    have hu : dist (Q.F t) (P.F t) ≤ dist Q P :=
      BoundedContinuousFunction.dist_coe_le_dist
        (f := Q.restriction) (g := P.restriction) ⟨(t:ℂ),hz⟩
    rw [dist_eq_norm,dist_comm Q P] at hu
    exact (Complex.re_le_norm (Q.F t)).trans ((norm_le_norm_sub_add (Q.F t) (P.F t)).trans
      (add_le_add ((hu.trans hQ).trans (inv_le_one_of_one_le₀ hL)) (hM t hz)))
  have hright : 1 + E + √(volume.real X.K / (2*π)) ≤ (2 + (1+M)/m^2) * L := by
    have hscale : (1+M) / m^2 * L = R^2 * (1+M) := by unfold L; field_simp
    rw [add_mul,hscale]
    change 1 ≤ L at hL
    linarith only [hE,hL,harea,
      mul_le_mul_of_nonneg_right (show R ≤ R^2 by nlinarith) (show 0 ≤ 1+M by positivity)]
  have hleft : 1 + E - (X.entry 0).re ≤ 2 * (exp (2/m) * exp (-a*L)) := by
    have hv : 1 - (X.entry 0).re ≤ E := Q.physical_vacuum_loss hs hR ha1
    linarith only [hv,hE']
  change (1 + E - (X.entry 0).re) * (1 + E + √(volume.real X.K / (2*π))) ≤
    2 * exp (2/m) * (2 + (1+M)/m^2) * L * exp (-a * L)
  exact (mul_le_mul hleft hright (by unfold E; positivity) (by positivity)).trans_eq (by ring)

#print axioms physical_vacuum_loss
#print axioms physical_budget
end Wigner.Oval.StripProfile
