module
public import OvalAngularJump
public import OvalNearDiskPower

@[expose] public section

/-! The low-frequency estimate in the near-disk argument uses cancellation
against the constant profile. The interior Cauchy integral is controlled by
the squared radius and the uniform angular derivative bound. -/
noncomputable section
namespace Wigner.Oval.BoundaryQuotient
open Real MeasureTheory Set Filter Topology
open scoped NNReal

variable {s : ℝ → ℝ} {δ b : ℝ} {K : ℝ≥0}

/-- Every normalized radial weight is bounded by one above the unit radius. -/
private theorem radial_weight_le (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    ‖radialMomentWeight k k x‖ ≤ 1 := by
  have hx' : 0 ≤ x := by linarith
  have hu : 1 ≤ √x := by nlinarith [Real.sq_sqrt hx',Real.sqrt_nonneg x]
  have h := (momentRadius_range (r := fun _ => √x) (u := 1) hu).2
  simp only [momentRadius,Real.sq_sqrt hx'] at h
  rw [radialMomentWeight,show (k : ℝ) - k * x = k * (1-x) by ring,
    Real.exp_natCast_mul,← mul_pow,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  exact pow_le_one₀ (by positivity) h

private theorem primitive_close (k : ℕ) {x : ℝ} (hx : x ∈ Icc 1 (1+3*δ)) :
    ‖radialMomentPrimitive k k x - radialMomentPrimitive k k 1‖ ≤ 3*δ := by
  have hw : Continuous (radialMomentWeight k k) := by unfold radialMomentWeight; fun_prop
  unfold radialMomentPrimitive
  rw [intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _)
    (hw.intervalIntegrable _ _)]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans
  · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    linarith [hx.2]
  · intro u hu
    rw [uIoc_of_le hx.1] at hu
    exact radial_weight_le _ hu.1.le

/-- Bounds every moment, including the finite block before spectral decay
begins. The constant profile has zero moment by the same primitive identity. -/
theorem angularMoment_near_disk (hs : LipschitzWith K s)
    (hp : Function.Periodic s (2*π)) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (hr : ∀ t, s t ∈ Icc 1 (1+3*δ)) (k : ℕ) :
    ‖angularMoment k 0 s‖ ≤ 3 * δ * k := by
  have he := angularMoment_eq_primitive hs hp hd
    (fun t => Icc_subset_Icc zero_le_one le_rfl (hr t)) k 0
  have hz := angularMoment_eq_primitive (LipschitzWith.const (α := ℝ) (1 : ℝ))
    (fun _ => rfl) (Eventually.of_forall (fun _ => differentiableAt_const _))
    (U := 1) (fun _ => ⟨zero_le_one,le_rfl⟩) k 0
  have h0 : primitiveMoment k k (fun _ => 1) = 0 := by
    simpa [angularMoment] using hz.symm
  rw [he,add_zero,← sub_zero (primitiveMoment _ _ _),← h0]
  let P := radialMomentPrimitive k k
  have hw : Continuous (radialMomentWeight k k) := by unfold radialMomentWeight; fun_prop
  have hc : Continuous P := continuous_iff_continuousAt.mpr fun v =>
    (intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable 0 v)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt).continuousAt
  let F := fun t : ℝ => Complex.exp (t * Complex.I) ^ k * (P (s t) : ℂ)
  let G := fun t : ℝ => Complex.exp (t * Complex.I) ^ k * (P 1 : ℂ)
  have hf : Continuous F := by
    have hc' := hs.continuous
    unfold F; fun_prop
  have hg : Continuous G := by unfold G; fun_prop
  unfold primitiveMoment
  rw [← mul_sub,← intervalIntegral.integral_sub (hf.intervalIntegrable (-π) π)
    (hg.intervalIntegrable (-π) π),norm_mul,norm_div,norm_neg,Complex.norm_natCast,
    norm_mul,Complex.norm_of_nonneg Real.pi_pos.le]
  have hbound : ∀ t : ℝ, ‖F t - G t‖ ≤ 3*δ := by
    intro t
    rw [show F t - G t = Complex.exp (t * Complex.I) ^ k * ↑(P (s t) - P 1) by
        rw [Complex.ofReal_sub,mul_sub], norm_mul,norm_pow,
      Complex.norm_exp_ofReal_mul_I,one_pow,one_mul,Complex.norm_real]
    exact primitive_close k (hr t)
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (a := -π) (b := π) (f := fun t => F t - G t) (fun t _ => hbound t)) (by positivity)).trans
  rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < π - -π),Complex.norm_ofNat]
  exact le_of_eq (by field_simp; ring)

/-- The exact speed bound used on the contour. -/
theorem radialMomentCurve_speed (hs : LipschitzWith 4 s)
    {t : ℝ} (ht : DifferentiableAt ℝ s t) (h1 : 1 ≤ s t) :
    ‖deriv (radialMomentCurve s) t‖ ≤ 5 := by
  have hpos : 0 < s t := by linarith
  have hu : 1 ≤ √(s t) := by nlinarith [Real.sq_sqrt hpos.le,Real.sqrt_nonneg (s t)]
  have hq := (momentRadius_range (r := fun _ => √(s t)) (u := 1) hu).2
  simp only [momentRadius,Real.sq_sqrt hpos.le] at hq
  have hk : |exp (1 - s t)/(2 * √(s t)) - √(s t) * exp (1 - s t)| ≤ 1 := by
    have h0 : 0 ≤ exp (1 - s t)/(2 * √(s t)) := by positivity
    have h2 : exp (1 - s t)/(2 * √(s t)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by
        linarith [Real.exp_le_one_iff.mpr (sub_nonpos.mpr h1)])
    rw [abs_le]
    exact ⟨by linarith, by linarith [show 0 ≤ √(s t)*exp (1-s t) by positivity]⟩
  have hder : ‖deriv s t‖ ≤ 4 := by simpa using (norm_deriv_le_of_lipschitz (x₀ := t) hs)
  let Q : ℝ → ℝ := fun x => √(s x) * exp (1 - s x)
  have hQ : HasDerivAt Q
      ((exp (1 - s t)/(2 * √(s t)) - √(s t) * exp (1 - s t)) * deriv s t) t := by
    exact ((ht.hasDerivAt.sqrt hpos.ne').fun_mul
      (ht.hasDerivAt.const_sub 1).exp).congr_deriv (by ring)
  let E := fun x : ℝ => Complex.exp (x*Complex.I)
  have hE : HasDerivAt E (E t * Complex.I) t := by
    simpa only [E, Complex.ofReal_one, one_mul] using
      (((hasDerivAt_id' t).ofReal_comp).mul_const Complex.I).cexp
  have hc := (hE.fun_mul hQ.ofReal_comp).deriv
  change ‖deriv (fun x => E x * ↑(Q x)) t‖ ≤ _
  rw [hc]
  apply (norm_add_le _ _).trans
  simp only [norm_mul,E,Complex.norm_exp_ofReal_mul_I,Complex.norm_I,one_mul,
    Complex.norm_real,Q,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_pos (Real.exp_pos _)]
  rw [Real.norm_eq_abs] at hder
  linarith [mul_le_mul hk hder (abs_nonneg _) zero_le_one]

theorem angularDensity_zero (s : ℝ → ℝ) (t : ℝ) :
    angularDensity 0 s t = (s t : ℂ) - 1 := by
  simp [angularDensity]

theorem radialMomentCurve_size {t : ℝ} (h1 : 1 ≤ s t) :
    1 - (s t - 1) ≤ ‖radialMomentCurve s t‖ ∧ ‖radialMomentCurve s t‖ ≤ 1 := by
  have hx : 0 ≤ s t := by linarith
  have hu : 1 ≤ √(s t) := by nlinarith [Real.sq_sqrt hx,Real.sqrt_nonneg (s t)]
  have hq := momentRadius_range (r := fun _ => √(s t)) (u := 1) hu
  simp only [momentRadius,Real.sq_sqrt hx] at hq
  rw [radialMomentCurve,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.norm_of_nonneg (by positivity)]
  exact hq

/-- Uniform interior estimate from the speed and the radial separation. -/
theorem angularCauchy_near_disk (hs : LipschitzWith 4 s)
    (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    (hr : ∀ t, s t ∈ Icc 1 (1+3*δ)) (hb : 0 < b)
    (hsep : 3 * δ ≤ (1 - exp (-b))/2)
    {w : ℂ} (hw : ‖w‖ ≤ exp (-b)) :
    ‖angularCauchy (radialMomentCurve s) (angularDensity 0 s) w‖ ≤ 30 * δ / (1 - exp (-b)) := by
  have hδ : 0 ≤ δ := by linarith [(hr 0).1,(hr 0).2]
  have hp := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hb))
  have hbound : ∀ᵐ t : ℝ, ‖angularDensity 0 s t * deriv (radialMomentCurve s) t /
      (radialMomentCurve s t - w)‖ ≤ (3 * δ * 5) / ((1 - exp (-b))/2) := by
    filter_upwards [hd] with t ht
    obtain ⟨h1,h2⟩ := hr t
    have hu := (radialMomentCurve_size h1).1
    have hv := norm_sub_norm_le (radialMomentCurve s t) w
    rw [norm_div,norm_mul,angularDensity_zero,← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h1)]
    exact div_le_div₀ (by positivity)
      (mul_le_mul (by linarith : s t - 1 ≤ 3*δ) (radialMomentCurve_speed hs ht h1)
        (norm_nonneg _) (by positivity))
      (by positivity) (by linarith)
  rw [angularCauchy,norm_mul,norm_inv,norm_mul,norm_mul,Complex.norm_ofNat,
    Complex.norm_of_nonneg Real.pi_pos.le,Complex.norm_I,mul_one]
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const_ae
    (a := -π) (b := π) (f := fun t => angularDensity 0 s t * deriv (radialMomentCurve s) t /
      (radialMomentCurve s t - w)) (hbound.mono (fun _ h _ => h))) (by positivity)).trans
  rw [abs_of_pos (by linarith [Real.pi_pos] : 0 < π - -π)]
  exact le_of_eq (by field_simp; ring)

#print axioms angularMoment_near_disk
#print axioms radialMomentCurve_speed
#print axioms angularDensity_zero
#print axioms radialMomentCurve_size
#print axioms angularCauchy_near_disk
end Wigner.Oval.BoundaryQuotient
