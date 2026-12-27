module
public import OvalVacuumMoments
public import GenericStripGamma

@[expose] public section

/-! Physical radial vacuum entries for the generic strip perturbations. -/
noncomputable section

namespace Wigner.Oval
open Real MeasureTheory Set Wigner.Fock Wigner.Strip.Generic

private theorem generic_vacuum_ray (t : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in 0..R, (x : ℂ) * cross 1 (circleMap 0 x t) 0 0) =
    ↑((1 - exp (-R^2)) / (2*π)) := by
  let g := fun x : ℝ => -exp (-x^2) / (2*π)
  have hd (x : ℝ) : HasDerivAt g (x * (exp (-x^2)/π)) x := by
    have H := (((((hasDerivAt_id' x).pow 2).neg).exp).neg).div_const (2*π)
    convert H using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := R) (fun x _ => hd x)
    ((show Continuous (fun x : ℝ => x * (exp (-x^2)/π)) by fun_prop).intervalIntegrable _ _)
  have hval : g R - g 0 = (1-exp (-R^2))/(2*π) := by
    unfold g
    rw [zero_pow (by decide : 2 ≠ 0), neg_zero, exp_zero]
    ring
  rw [← hval,← he,← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : 0 ≤ x := (show x ∈ Icc (0:ℝ) R by rwa [← uIcc_of_le hR]).1
  dsimp only
  rw [cross_vacuum zero_lt_one,norm_circleMap_zero,abs_of_nonneg hx']
  simp

private theorem generic_period_shift {f : ℝ → ℝ}
    (hp : Function.Periodic f (2 * π)) :
    (∫ t in -π..π, f t) = ∫ t in 0..2*π, f t := by
  have he := hp.intervalIntegral_add_eq (-π) 0
  simpa only [zero_add, show -π + 2*π = π by ring] using he

/-- Exact vacuum loss for the compact radial mask and the canonical angular mean. -/
theorem HasRadialMask.vacuum_loss_angular_mean {K : Set ℂ} {r : ℝ → ℝ}
    (hr : HasRadialMask K r) (hK : IsCompact K) (hc : Continuous r)
    (hp : Function.Periodic r (2 * π)) :
    1 - (∫ z in K, cross 1 z 0 0).re = angularMean (fun t => exp (-(r t)^2)) := by
  rw [hr.integral hK (cross_continuous 1 0 0)]
  simp_rw [generic_vacuum_ray _ (hr.1 _)]
  rw [intervalIntegral.integral_ofReal,Complex.ofReal_re]
  have hper : Function.Periodic (fun t => (1 - exp (-(r t)^2))/(2*π)) (2*π) :=
    fun t => by change (_ - exp (-(r (t+2*π))^2))/(2*π) = _; rw [hp t]
  rw [generic_period_shift hper]
  unfold angularMean
  rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun t => exp (-(r t)^2)) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul]
  have hπ : 2*π ≠ 0 := by positivity
  field_simp
  ring

#print axioms HasRadialMask.vacuum_loss_angular_mean


private theorem generic_radial_primitive (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    radialMomentPrimitive k 1 s = exp k * (gammaTail k 0 - gammaTail k s) := by
  rw [gammaTail, gammaTail, intervalIntegral.integral_Ioi_sub_Ioi (gammaDensity_integrable k) hs,
    radialMomentPrimitive, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : 0 ≤ u := (show u ∈ Icc (0 : ℝ) s by rwa [← uIcc_of_le hs]).1
  dsimp only
  unfold radialMomentWeight gammaDensity
  rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hu',
    show (1/2:ℝ)*k = k/2 by ring, exp_sub, Real.exp_neg]
  ring

private theorem generic_cos_integral (k : ℕ) (hk : k ≠ 0) :
    ∫ t in 0..2*π, cos ((k : ℝ)*t) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hs : sin ((k:ℝ)*(2*π)) = 0 := by
    simpa only [zero_add, sin_zero] using Real.sin_add_nat_mul_two_pi 0 k
  rw [intervalIntegral.integral_comp_mul_left cos hk', integral_cos, mul_zero, sin_zero,
    hs, sub_self, smul_zero]

/-- The actual real vacuum cross entry is the normalized negative angular Gamma tail. -/
theorem HasRadialMask.vacuum_cross_gamma {K : Set ℂ} {r : ℝ → ℝ}
    (hr : HasRadialMask K r) (hK : IsCompact K) (hc : Continuous r)
    (hp : Function.Periodic r (2 * π)) {k : ℕ} (hk : k ≠ 0) :
    (∫ z in K, cross 1 z 0 k).re =
      -((√2)^k / √(k.factorial : ℝ)) *
        angularMean (fun t => cos ((k : ℝ)*t) * gammaTail k ((r t)^2)) := by
  let G := fun t : ℝ => gammaTail k ((r t)^2)
  have hG : Continuous G := gammaTail_continuous_comp k (hc.pow 2) (fun _ => sq_nonneg _)
  let C := fun t : ℝ => cos ((k:ℝ)*t)
  have hC : Continuous C := by unfold C; fun_prop
  have hCper : Function.Periodic C (2*π) := fun t => by
    unfold C
    rw [mul_add, Real.cos_add_nat_mul_two_pi]
  have hGper : Function.Periodic G (2*π) := fun t => by unfold G; rw [hp t]
  let f : ℝ → ℂ := fun t =>
    Complex.exp (t * Complex.I)^k * ((exp k * (gammaTail k 0 - G t) : ℝ) : ℂ)
  have hf : Continuous f := by unfold f; fun_prop
  have he (t : ℝ) : (Complex.exp (t * Complex.I)^k *
      (radialMomentPrimitive k 1 ((r t)^2) : ℂ)) = f t := by
    rw [generic_radial_primitive k (sq_nonneg _)]
  have hbase := hr.vacuum_moment (k := k) (d := 1) (s := fun t => (r t)^2)
    hK zero_lt_one (by simp) hk
  rw [primitiveMoment] at hbase
  simp_rw [he] at hbase
  have hfac (I : ℂ) : -(↑(vacuumMomentFactor k 1) * (-(k:ℂ)/(2*π)*I)) =
      (↑(vacuumMomentFactor k 1*(k:ℝ)/(2*π)):ℂ)*I := by
    push_cast
    ring
  have hfRe : (∫ t in -π..π, f t).re =
      ∫ t in -π..π, C t * (exp k * (gammaTail k 0 - G t)) := by
    change Complex.reCLM (∫ t in -π..π, f t) = _
    rw [← Complex.reCLM.intervalIntegral_comp_comm (hf.intervalIntegrable _ _)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only [f, C, Complex.reCLM_apply]
    rw [← Complex.exp_natCast_mul, ← mul_assoc,
      show (k:ℂ)*(t:ℂ) = (((k:ℝ)*t:ℝ):ℂ) by push_cast; rfl, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, add_zero, mul_zero, zero_mul, sub_zero]
  have hshift := generic_period_shift
    (f := fun t => C t * (exp k * (gammaTail k 0 - G t)))
    (fun t => by dsimp only; rw [hCper t, hGper t])
  have hint : (∫ t in 0..2*π, C t * (exp k * (gammaTail k 0 - G t))) =
      -exp k * ∫ t in 0..2*π, C t * G t := by
    simp_rw [show ∀ t, C t * (exp k * (gammaTail k 0 - G t)) =
      exp k * (gammaTail k 0 * C t - C t * G t) by intro t; ring]
    have ha : IntervalIntegrable (fun t => gammaTail k 0 * C t) volume 0 (2*π) :=
      (continuous_const.mul hC).intervalIntegrable _ _
    have hb : IntervalIntegrable (fun t => C t * G t) volume 0 (2*π) :=
      (hC.mul hG).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ha hb, intervalIntegral.integral_const_mul]
    have hzero : (∫ t in 0..2*π, C t) = 0 := generic_cos_integral k hk
    rw [hzero]
    ring
  rw [hbase, hfac, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hfRe, hshift, hint]
  change _ = -((√2)^k / √(k.factorial : ℝ)) * angularMean (fun t => C t * G t)
  unfold angularMean vacuumMomentFactor
  rw [sqrt_one, mul_one, mul_one, exp_neg]
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  have hf' : √(k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

#print axioms HasRadialMask.vacuum_cross_gamma
end Wigner.Oval
