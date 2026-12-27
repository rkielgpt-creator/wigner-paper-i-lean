module
public import EndpointConvex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-!
# Entire endpoint profiles, positive curvature and critical strip convergence
-/
noncomputable section
namespace Wigner.Strip.Endpoint

open Real Filter Topology

/-- Entire continuation of the real polar radius. -/
def radiusExt (k : ℕ) (z : ℂ) : ℂ := 1 + (amplitude k : ℂ) * Complex.cos (k*z)

theorem radiusExt_real (k : ℕ) (t : ℝ) : radiusExt k t = (radius k t : ℂ) := by
  unfold radiusExt radius
  push_cast
  rfl

theorem radiusExt_entire (k : ℕ) : Differentiable ℂ (radiusExt k) := by
  unfold radiusExt
  fun_prop

theorem radiusExt_periodic (k : ℕ) : Function.Periodic (radiusExt k) (2*(π:ℂ)) := by
  intro z
  unfold radiusExt
  rw [mul_add, Complex.cos_periodic.nat_mul k]

private theorem cos_bound (z : ℂ) : ‖Complex.cos z‖ ≤ exp |z.im| := by
  rw [Complex.cos, norm_div, Complex.norm_two]
  refine (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num)).trans ?_
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
    Complex.neg_im, neg_neg]
  linarith only [Real.exp_le_exp.mpr (neg_le_abs z.im), Real.exp_le_exp.mpr (le_abs_self z.im)]

/-- Uniform k^(-1/4) bound even on the two boundary lines of the critical strip. -/
theorem radiusExt_strip {k : ℕ} (hk : 1 ≤ k) {z : ℂ} (hz : |z.im| ≤ log 2/2) :
    ‖radiusExt k z - 1‖ ≤ √((√(k:ℝ))⁻¹) := by
  have hp := amplitude_pos hk
  have h₁ : ‖Complex.cos (k*z)‖ ≤ exp (k*(log 2/2)) := by
    apply (cos_bound _).trans
    rw [Real.exp_le_exp, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
      zero_mul, add_zero, abs_mul, abs_of_nonneg (Nat.cast_nonneg k)]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)
  unfold radiusExt
  rw [add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg hp.le]
  refine (mul_le_mul_of_nonneg_left h₁ hp.le).trans ?_
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), sq (exp _), ← Real.exp_add,
    show (k:ℝ)*(log 2/2) + k*(log 2/2) = k*log 2 by ring, Real.exp_natCast_mul,
    Real.exp_log (by norm_num)]
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  apply le_of_eq
  apply mul_left_cancel₀ (show √(k:ℝ) ≠ 0 by positivity)
  rw [balance k hk, mul_inv_cancel₀ (by positivity)]

theorem radiusExt_uniform :
    TendstoUniformlyOn radiusExt (fun _ => 1) atTop {z : ℂ | |z.im| ≤ log 2/2} := by
  have ht : Tendsto (fun k : ℕ => √(k:ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun k : ℕ => √((√(k:ℝ))⁻¹)) atTop (𝓝 0) := by
    simpa using ht.inv_tendsto_atTop.sqrt
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [eventually_ge_atTop 1, hlim.eventually (gt_mem_nhds hε)] with k hk h
  intro z hz
  rw [dist_comm, dist_eq_norm]
  exact (radiusExt_strip hk hz).trans_lt h

theorem radius_deriv (k : ℕ) :
    deriv (radius k) = fun t => amplitude k * (-sin (k*t) * k) := by
  funext t
  have H := ((((hasDerivAt_id' t).const_mul (k:ℝ)).cos.const_mul (amplitude k)).const_add 1).deriv
  unfold radius
  simpa only [mul_one] using H

theorem radius_second (k : ℕ) (t : ℝ) :
    deriv (deriv (radius k)) t = -(k:ℝ)^2 * amplitude k * cos (k*t) := by
  rw [radius_deriv]
  have H := (((((hasDerivAt_id' t).const_mul (k:ℝ)).sin.neg).mul_const (k:ℝ)).const_mul
    (amplitude k)).deriv
  simp only [Pi.neg_apply] at H
  rw [H]
  ring

theorem curvature_numerator {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ)^2 * amplitude k ≤ 1/8)
    (t : ℝ) :
    0 < radius k t ^ 2 + 2*(deriv (radius k) t)^2 - radius k t * deriv (deriv (radius k)) t := by
  have hr := (rho_bounds hk hs (direction_unit t)).1
  rw [rho_direction] at hr
  have hd : deriv (deriv (radius k)) t ≤ 1/8 := by
    have hp : 0 ≤ (k:ℝ)^2 * amplitude k := by have := amplitude_pos hk; positivity
    rw [radius_second]
    linarith only [hs, mul_le_mul_of_nonneg_left (neg_one_le_cos (k*t)) hp]
  have h₁ : 0 < radius k t := by linarith
  have h₂ : 0 < radius k t - deriv (deriv (radius k)) t := by linarith
  linarith only [mul_pos h₁ h₂, sq_nonneg (deriv (radius k) t)]

/-- Signed curvature in polar coordinates. -/
def polarCurvature (k : ℕ) (t : ℝ) : ℝ :=
  let r := radius k t
  let v := deriv (radius k) t
  (r^2 + 2*v^2 - r * deriv (deriv (radius k)) t) / ((r^2+v^2) * √(r^2+v^2))

theorem positive_curvature : ∀ᶠ k : ℕ in atTop, ∀ t : ℝ, 0 < radius k t ∧
    0 < polarCurvature k t := by
  filter_upwards [eventually_ge_atTop 1, curvature_small] with k hk hs
  intro t
  have hr := (rho_bounds hk hs (direction_unit t)).1
  rw [rho_direction] at hr
  have hp : 0 < radius k t := by linarith
  exact ⟨hp, div_pos (curvature_numerator hk hs t) (by positivity)⟩

theorem even_symmetry {k : ℕ} (hk : Even k) (z : ℂ) :
    ‖-z‖ ≤ radius k (-z).arg ↔ ‖z‖ ≤ radius k z.arg := by
  by_cases hz : z = 0
  · simp [hz]
  have he : direction (-z).arg = -direction z.arg := by
    apply smul_right_injective ℂ (norm_ne_zero_iff.mpr hz)
    have h₁ := direction_eq (-z)
    rw [norm_neg] at h₁
    dsimp only
    rw [h₁, smul_neg, direction_eq]
  rw [norm_neg, ← rho_direction, ← rho_direction, he]
  simp only [rho, hk.neg_pow]

#print axioms radiusExt_entire
#print axioms radiusExt_periodic
#print axioms radiusExt_strip
#print axioms radiusExt_uniform
#print axioms positive_curvature
#print axioms even_symmetry
end Wigner.Strip.Endpoint
