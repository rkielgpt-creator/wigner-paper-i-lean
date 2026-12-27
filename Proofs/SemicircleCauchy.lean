module
public import Mathlib.Analysis.Complex.MeanValue
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

@[expose] public section

/-!
The unweighted Cauchy transform in the planar setup, bp:interior.

For z in the upper half-plane, the Joukowski parameter w inside the disk
satisfies 2zw = 1 + w². After u = cos θ the integrand splits into two
oppositely oriented boundary values of a single holomorphic function.
The circle mean evaluates the integral without termwise integration.
-/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Metric

private def semicircleKernel (w p : ℂ) : ℂ := w / 2 * (1 - p ^ 2) / (1 - w * p)

private lemma kernel_den_ne {w p : ℂ} (hw : ‖w‖ < 1) (hp : ‖p‖ ≤ 1) :
    1 - w * p ≠ 0 := by
  have h : ‖w * p‖ < ‖(1 : ℂ)‖ := by
    rw [norm_mul, norm_one]
    exact (mul_le_of_le_one_right (norm_nonneg w) hp).trans_lt hw
  exact sub_ne_zero.mpr (ne_of_apply_ne norm h.ne')

private lemma kernel_diff {w p : ℂ} (hw : ‖w‖ < 1) (hp : ‖p‖ ≤ 1) :
    DifferentiableAt ℂ (semicircleKernel w) p := by
  have h := kernel_den_ne hw hp
  unfold semicircleKernel
  fun_prop (disch := assumption)

private lemma kernel_integral {w : ℂ} (hw : ‖w‖ < 1) :
    (∫ t : ℝ in 0..2 * π, semicircleKernel w (circleMap 0 1 t)) = (π : ℂ) * w := by
  have h : circleAverage (semicircleKernel w) 0 1 = semicircleKernel w 0 := by
    apply circleAverage_of_differentiable_on_off_countable countable_empty
    · intro p hp
      apply (kernel_diff hw _).continuousAt.continuousWithinAt
      simpa [mem_closedBall] using hp
    · intro p hp
      apply kernel_diff hw
      have h : ‖p‖ < 1 := by simpa [mem_ball] using hp.1
      exact h.le
  rw [circleAverage_def, Complex.real_smul, Complex.ofReal_inv] at h
  have hp : ((2 * π : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply_fun (fun v => ((2 * π : ℝ) : ℂ) * v) at h
  rw [mul_inv_cancel_left₀ hp] at h
  rw [h]
  simp [semicircleKernel]
  ring

private lemma kernel_split {z w x p q : ℂ} (hz : z - x ≠ 0) (hzw : 2 * z * w = 1 + w ^ 2)
    (hw : ‖w‖ < 1) (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1)
    (hmul : p * q = 1) (hsum : p + q = 2 * x) :
    (1 - x ^ 2) / (z - x) = semicircleKernel w p + semicircleKernel w q := by
  have hd : (1 - w * p) * (1 - w * q) = 2 * w * (z - x) := by
    linear_combination w ^ 2 * hmul - w * hsum - hzw
  have hn : (1 - p ^ 2) * (1 - w * q) + (1 - q ^ 2) * (1 - w * p) = 4 * (1 - x ^ 2) := by
    linear_combination (2 + w * (p + q)) * hmul - (p + q + 2 * x) * hsum
  have hpd := kernel_den_ne hw hp
  have hqd := kernel_den_ne hw hq
  unfold semicircleKernel
  rw [div_add_div _ _ hpd hqd, div_eq_div_iff hz (mul_ne_zero hpd hqd), hd]
  linear_combination -(z - x) * (w / 2) * hn

private lemma kernel_half_integral {z w : ℂ} (hz : 0 < z.im) (hw : ‖w‖ < 1)
    (hzw : 2 * z * w = 1 + w ^ 2) :
    (∫ t : ℝ in 0..π, (1 - (Real.cos t : ℂ) ^ 2) / (z - Real.cos t)) = (π : ℂ) * w := by
  let F : ℝ → ℂ := fun t => semicircleKernel w (circleMap 0 1 t)
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun t => ?_
    exact (kernel_diff hw (p := circleMap 0 1 t) (by simp)).continuousAt.comp
      (continuous_circleMap 0 1).continuousAt
  have hs (t : ℝ) : (1 - (Real.cos t : ℂ) ^ 2) / (z - Real.cos t) =
      F t + F (2 * π - t) := by
    have ht : circleMap 0 1 (2 * π - t) = circleMap 0 1 (-t) := by
      rw [sub_eq_neg_add]
      exact periodic_circleMap _ _ _
    unfold F
    rw [ht]
    apply kernel_split _ hzw hw (by simp) (by simp)
    · rw [circleMap_zero_mul]
      simp [circleMap]
    · simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.cos_neg, Complex.sin_neg,
        Complex.ofReal_neg]
      ring
    · exact sub_ne_zero.mpr (ne_of_apply_ne Complex.im (by simpa using hz.ne'))
  simp_rw [hs]
  have hcr : Continuous (fun t => F (2 * π - t)) := by fun_prop
  rw [intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hcr.intervalIntegrable _ _),
    intervalIntegral.integral_comp_sub_left F, sub_zero, show 2 * π - π = π by ring,
    intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
      (hc.intervalIntegrable _ _)]
  exact kernel_integral hw

/-- Cauchy integral in the parameter inside the unit disk. -/
theorem semicircle_cauchy_param {z w : ℂ} (hz : 0 < z.im) (hw : ‖w‖ < 1)
    (hzw : 2 * z * w = 1 + w ^ 2) :
    (∫ u : ℝ in (-1)..1, (↑(Real.sqrt (1 - u ^ 2)) : ℂ) / (z - u)) = (π : ℂ) * w := by
  let f (u : ℝ) := (↑(Real.sqrt (1 - u ^ 2)) : ℂ) / (z - u)
  have hne (u : ℝ) : z - u ≠ 0 := sub_ne_zero.mpr
    (ne_of_apply_ne Complex.im (by simpa using hz.ne'))
  have hf : Continuous f := by
    unfold f
    fun_prop (disch := exact hne _)
  have h := intervalIntegral.integral_deriv_smul_comp (a := 0) (b := π)
    (f := Real.cos) (f' := fun t => -Real.sin t) (fun t _ => Real.hasDerivAt_cos t)
    Real.continuous_sin.neg.continuousOn hf
  rw [Real.cos_zero, Real.cos_pi, intervalIntegral.integral_symm (-1) 1] at h
  rw [← kernel_half_integral hz hw hzw]
  apply neg_injective
  rw [← h, ← intervalIntegral.integral_neg]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le Real.pi_pos.le] at ht
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  simp only [Function.comp_apply, f, Complex.real_smul, Complex.ofReal_neg]
  have hsq := congrArg Complex.ofReal (Real.sin_sq t)
  simp only [Complex.ofReal_pow, Complex.ofReal_sub, Complex.ofReal_one] at hsq
  rw [← Real.sin_sq, Real.sqrt_sq hs, ← hsq]
  ring

#print axioms semicircle_cauchy_param

private lemma semicircle_root {z v : ℂ} (hz : 0 < z.im)
    (hv : 0 ≤ v.im) (hv2 : v ^ 2 = z ^ 2 - 1) :
    ‖z - v‖ < 1 ∧ 2 * z * (z - v) = 1 + (z - v) ^ 2 := by
  have hp : (z - v) * (z + v) = 1 := by linear_combination -hv2
  refine ⟨?_, by linear_combination -hv2⟩
  have hpos : 0 < (z + v).im := by rw [Complex.add_im]; exact add_pos_of_pos_of_nonneg hz hv
  have hne : z + v ≠ 0 := ne_of_apply_ne Complex.im (by simpa using hpos.ne')
  have hnorm : 0 < ‖z + v‖ := norm_pos_iff.mpr hne
  have h := congrArg Complex.im (eq_inv_of_mul_eq_one_left hp)
  rw [Complex.inv_im, Complex.normSq_eq_norm_sq, eq_div_iff (by positivity)] at h
  have hg : 1 < ‖z + v‖ := by
    by_contra! hle
    have hg' : ‖z + v‖ ^ 2 ≤ 1 := by nlinarith
    rw [Complex.sub_im, Complex.add_im] at h
    nlinarith [mul_le_of_le_one_right hv hg', mul_nonneg hz.le (sq_nonneg ‖z + v‖)]
  rw [eq_inv_of_mul_eq_one_left hp, norm_inv]
  exact inv_lt_one_of_one_lt₀ hg

private lemma semicircle_sqrt_sq (r : ℂ) : Complex.sqrt r ^ 2 = r := by
  rw [Complex.sqrt, ← Complex.cpow_mul_ofNat, inv_mul_cancel₀ (by norm_num), Complex.cpow_one]

private lemma semicircle_sqrt_im (r : ℂ) : 0 ≤ (Complex.I * Complex.sqrt r).im := by
  rw [Complex.I_mul_im, Complex.sqrt, Complex.cpow_inv_two_re]
  exact Real.sqrt_nonneg _

/-- Cauchy transform of the semicircle weight on the unit segment, above the real axis. -/
theorem semicircle_cauchy {z : ℂ} (hz : 0 < z.im) :
    (∫ u : ℝ in (-1)..1, (↑(Real.sqrt (1 - u ^ 2)) : ℂ) / (z - u)) =
      (π : ℂ) * (z - Complex.I * Complex.sqrt (1 - z ^ 2)) := by
  obtain ⟨hw, hzw⟩ := semicircle_root hz (semicircle_sqrt_im (1 - z ^ 2)) (by
    rw [mul_pow, Complex.I_sq, semicircle_sqrt_sq]
    ring)
  exact semicircle_cauchy_param hz hw hzw

#print axioms semicircle_cauchy

/-- The affine version needed for moving projection endpoints. The square root in
the upper half-plane is the principal root of (z−a)(b−z), multiplied by i. -/
theorem segment_cauchy {a b : ℝ} (hab : a < b) {z : ℂ} (hz : 0 < z.im) :
    (∫ u : ℝ in a..b, (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) / (z - u)) =
      (π : ℂ) * (z - ((a + b) / 2 : ℝ) - Complex.I * Complex.sqrt ((z - a) * (b - z))) := by
  let r := (b - a) / 2
  let m := (a + b) / 2
  have hr : 0 < r := half_pos (sub_pos.mpr hab)
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let Z : ℂ := (z - m) / r
  let v : ℂ := Complex.I * Complex.sqrt ((z - a) * (b - z)) / r
  have hZ : 0 < Z.im := by
    unfold Z
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_pos hz hr
  have hv : 0 ≤ v.im := by
    unfold v
    rw [Complex.div_ofReal_im]
    exact div_nonneg (semicircle_sqrt_im _) hr.le
  have hv2 : v ^ 2 = Z ^ 2 - 1 := by
    unfold v Z
    rw [div_pow, div_pow, mul_pow, Complex.I_sq, semicircle_sqrt_sq]
    field_simp
    unfold r m
    push_cast
    ring
  obtain ⟨hw, hzw⟩ := semicircle_root hZ hv hv2
  let f (u : ℝ) := (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) / (z - u)
  have hchange := intervalIntegral.integral_comp_mul_add (a := -1) (b := 1) f hr.ne' m
  rw [show r * (-1) + m = a by unfold r m; ring,
    show r * 1 + m = b by unfold r m; ring, Complex.real_smul, Complex.ofReal_inv] at hchange
  have hcomp (x : ℝ) : f (r * x + m) = (↑(Real.sqrt (1 - x ^ 2)) : ℂ) / (Z - x) := by
    have hs : (r * x + m - a) * (b - (r * x + m)) = r ^ 2 * (1 - x ^ 2) := by
      unfold r m
      ring
    have hd : z - ((r * x + m : ℝ) : ℂ) = r * (Z - x) := by
      unfold Z
      push_cast
      field_simp
      ring
    unfold f
    rw [hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le, Complex.ofReal_mul, hd,
      mul_div_mul_left _ _ hr']
  simp_rw [hcomp, semicircle_cauchy_param hZ hw hzw] at hchange
  apply_fun (fun y => (r : ℂ) * y) at hchange
  rw [mul_inv_cancel_left₀ hr'] at hchange
  change (∫ u in a..b, f u) = _
  rw [← hchange]
  unfold Z v
  change _ = (π : ℂ) * (z - m - Complex.I * Complex.sqrt ((z - a) * (b - z)))
  field_simp

#print axioms segment_cauchy

end Wigner.Fock
