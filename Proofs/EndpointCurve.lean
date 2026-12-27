module
public import EndpointStrip
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-!
# The actual boundary of the harmonic example

The radial curve parametrizes exactly the frontier of the convex set.
Its Cartesian components are real analytic, with nonzero speed and
strictly positive determinant of velocity and acceleration.
-/
noncomputable section
namespace Wigner.Strip.Endpoint
open Real Filter Set Metric Topology

def boundaryCurve (k : ℕ) (t : ℝ) : ℂ := radius k t • direction t

theorem boundaryCurve_re (k : ℕ) :
    (fun t => (boundaryCurve k t).re) = radius k * cos := by
  funext t
  simp only [boundaryCurve, direction, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re, Pi.mul_apply]

theorem boundaryCurve_im (k : ℕ) :
    (fun t => (boundaryCurve k t).im) = radius k * sin := by
  funext t
  simp only [boundaryCurve, direction, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im, Pi.mul_apply]

theorem boundaryCurve_analytic (k : ℕ) (t : ℝ) :
    AnalyticAt ℝ (fun x => (boundaryCurve k x).re) t ∧
    AnalyticAt ℝ (fun x => (boundaryCurve k x).im) t := by
  have ht : AnalyticAt ℝ (fun x : ℝ => (k:ℝ)*x) t :=
    (analyticAt_const (v := (k:ℝ))).mul analyticAt_id
  have hr : AnalyticAt ℝ (radius k) t :=
    (analyticAt_const (v := (1:ℝ))).add
      ((analyticAt_const (v := amplitude k)).mul (analyticAt_cos.comp ht))
  rw [boundaryCurve_re, boundaryCurve_im]
  exact ⟨hr.mul analyticAt_cos, hr.mul analyticAt_sin⟩

private theorem radius_pos_of_small {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2*amplitude k ≤ 1/8)
    (t : ℝ) : 0 < radius k t := by
  rw [← rho_direction]
  exact lt_of_lt_of_le (by norm_num) (rho_bounds hk hs (direction_unit t)).1

theorem boundaryCurve_mem {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2*amplitude k ≤ 1/8)
    (t : ℝ) : boundaryCurve k t ∈ {z : ℂ | ‖z‖ ≤ radius k z.arg} := by
  have hp := radius_pos_of_small hk hs t
  have hm : ‖boundaryCurve k t‖ = radius k t := by
    rw [boundaryCurve, norm_smul, Real.norm_of_nonneg hp.le, direction_unit, mul_one]
  have he : direction (boundaryCurve k t).arg = direction t := by
    apply smul_right_injective ℂ hp.ne'
    dsimp only
    have h := direction_eq (boundaryCurve k t)
    rw [hm] at h
    exact h
  change ‖boundaryCurve k t‖ ≤ radius k (boundaryCurve k t).arg
  rw [hm, ← rho_direction k (boundaryCurve k t).arg, he, rho_direction]

theorem frontier_of_small {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2*amplitude k ≤ 1/8) :
    frontier {z : ℂ | ‖z‖ ≤ radius k z.arg} = Set.range (boundaryCurve k) := by
  let S := {z : ℂ | ‖z‖ ≤ radius k z.arg}
  have ho : (0:ℂ) ∈ interior S := mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (closedBall_mem_nhds _ (by norm_num : (0:ℝ) < 7/8))
      (ball_of_small hk hs))
  rw [(compact_of_small hk hs).isClosed.frontier_eq]
  ext z
  constructor
  · rintro ⟨hz,hn⟩
    have hle : ‖z‖ ≤ radius k z.arg := hz
    have he : ‖z‖ = radius k z.arg := by
      apply hle.eq_or_lt.resolve_right
      intro ht
      have hp := radius_pos_of_small hk hs z.arg
      have h₁ : 0 < 1 - ‖z‖ / radius k z.arg := sub_pos.mpr ((div_lt_one hp).mpr ht)
      have h₂ := (convex_of_small hk hs).combo_interior_self_mem_interior
        ho (boundaryCurve_mem hk hs z.arg) h₁ (div_nonneg (norm_nonneg z) hp.le) (by ring)
      rw [smul_zero, zero_add, boundaryCurve, smul_smul, div_mul_cancel₀ _ hp.ne', direction_eq] at h₂
      exact hn h₂
    exact ⟨z.arg, by rw [boundaryCurve, ← he, direction_eq]⟩
  · rintro ⟨t,rfl⟩
    refine ⟨boundaryCurve_mem hk hs t, ?_⟩
    intro h
    obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h)
    have hnew : (radius k t + ε/2) • direction t ∈ ball (boundaryCurve k t) ε := by
      rw [mem_ball, dist_eq_norm, boundaryCurve, ← sub_smul, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by positivity), direction_unit, mul_one]
      linarith
    have hu := (supports_iff hk hs _).mp (hb hnew) _ (direction_unit t)
    rw [supporting_smul, support_self k (direction_unit t), rho_direction] at hu
    linarith only [hu, mul_pos hε (radius_pos_of_small hk hs t)]

theorem boundary_frontier : ∀ᶠ k : ℕ in atTop,
    frontier {z : ℂ | ‖z‖ ≤ radius k z.arg} = Set.range (boundaryCurve k) := by
  filter_upwards [eventually_ge_atTop 1, curvature_small] with k hk hs
  exact frontier_of_small hk hs

theorem curve_speed_det (k : ℕ) (t : ℝ) :
    let X := fun x => (boundaryCurve k x).re
    let Y := fun x => (boundaryCurve k x).im
    (deriv X t)^2 + (deriv Y t)^2 = radius k t ^ 2 + (deriv (radius k) t)^2 ∧
      deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t =
        radius k t ^ 2 + 2*(deriv (radius k) t)^2 - radius k t * deriv (deriv (radius k)) t := by
  dsimp only
  rw [boundaryCurve_re, boundaryCurve_im]
  have hr (x : ℝ) := (show DifferentiableAt ℝ (radius k) x by unfold radius; fun_prop).hasDerivAt
  have hd (x : ℝ) := (show DifferentiableAt ℝ (deriv (radius k)) x by rw [radius_deriv]; fun_prop).hasDerivAt
  have hx : deriv (radius k * cos) = deriv (radius k) * cos - radius k * sin := by
    funext x
    rw [((hr x).mul (hasDerivAt_cos x)).deriv]
    simp only [Pi.sub_apply, Pi.mul_apply, mul_neg, sub_eq_add_neg]
  have hy : deriv (radius k * sin) = deriv (radius k) * sin + radius k * cos := by
    funext x
    exact ((hr x).mul (hasDerivAt_sin x)).deriv
  have hxx := (((hd t).mul (hasDerivAt_cos t)).sub ((hr t).mul (hasDerivAt_sin t))).deriv
  have hyy := (((hd t).mul (hasDerivAt_sin t)).add ((hr t).mul (hasDerivAt_cos t))).deriv
  rw [hx, hy, hxx, hyy]
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
  constructor
  · linarith only [congrArg (fun z => z * (radius k t ^ 2 + (deriv (radius k) t)^2))
      (cos_sq_add_sin_sq t)]
  · linarith only [congrArg (fun z => z * (radius k t ^ 2 + 2*(deriv (radius k) t)^2 -
        radius k t * deriv (deriv (radius k)) t)) (cos_sq_add_sin_sq t)]

theorem regular_positive_curve : ∀ᶠ k : ℕ in atTop, ∀ t : ℝ,
    let X := fun x => (boundaryCurve k x).re
    let Y := fun x => (boundaryCurve k x).im
    0 < (deriv X t)^2 + (deriv Y t)^2 ∧
      0 < deriv X t * deriv (deriv Y) t - deriv Y t * deriv (deriv X) t := by
  filter_upwards [eventually_ge_atTop 1, curvature_small] with k hk hs
  intro t
  obtain ⟨h₁,h₂⟩ := curve_speed_det k t
  dsimp only
  rw [h₁,h₂]
  have hp := radius_pos_of_small hk hs t
  exact ⟨by positivity, curvature_numerator hk hs t⟩

#print axioms boundary_frontier
#print axioms boundaryCurve_analytic
#print axioms regular_positive_curve

end Wigner.Strip.Endpoint
