module
public import WignerOpposingSeparatedGPhaseDot
public import WignerOpposingTubeResidualDot
public import Mathlib.Analysis.Complex.Exponential

@[expose] public section

/-! The actual complex Gaussian residual on signed root coordinates
at intermediate/high frequency. The high chart retains the q²
real Gaussian (with all three literal residual coefficients). -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex

def separatedHighAReDot (b a : ℝ) (p : BandPoint) : ℝ :=
  1/4+highMinusRatio b p^2/(4*b*scaledDen a p)

def separatedHighBReDot (b a : ℝ) (p : BandPoint) : ℝ :=
  1/4+highPlusRatio b p^2/(4*b*scaledDen a p)

def separatedHighCReDot (b a : ℝ) (p : BandPoint) : ℝ :=
  -1/2+highMinusRatio b p*highPlusRatio b p/(2*b*scaledDen a p)

/-- The unscaled high real coefficients in the same exact chart as
the author's high_imaginary_residuals_exact. -/
theorem separatedHigh_real_coefficients_dot {b σ q z t : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hq : 0 < q) (hz : 0 < z) (ht : 0 < t) :
    let τ := q*z
    let p : BandPoint := ((1/q,gamma b τ t),z)
    let a := σ/q
    let s := frequency σ τ
    (1/σ)*(coeffA b s t).re=separatedHighAReDot b a p ∧
      (1/σ)*(coeffB b s t).re=separatedHighBReDot b a p ∧
      (1/σ)*(coeffC b s t).re=separatedHighCReDot b a p := by
  intro τ p a s
  have hr' : scaledDen a p ≠ 0 := by unfold scaledDen p; positivity
  have hratio : σ^2+τ^2=q^2*scaledDen a p := by
    unfold τ scaledDen a p
    field_simp [hq.ne']
  obtain ⟨hm,hp⟩ := high_u_ratios hb hq hz ht
  change uMinus t=q*highMinusRatio b p at hm
  change uPlus t=q*highPlusRatio b p at hp
  refine ⟨?_,?_,?_⟩
  · rw [coeffA_re,hm,hratio]
    unfold separatedHighAReDot
    field_simp [hb.ne',hσ.ne',hq.ne',hr']
  · rw [coeffB_re,hp,hratio]
    unfold separatedHighBReDot
    field_simp [hb.ne',hσ.ne',hq.ne',hr']
  · rw [coeffC_re,hm,hp,hratio]
    unfold separatedHighCReDot
    field_simp [hb.ne',hσ.ne',hq.ne',hr']

def separatedHighResidualADot (b a ν : ℝ) (p : BandPoint) : ℂ :=
  (separatedHighAReDot b a p:ℂ)+((p.1.1^2*highAIm b a ν p:ℝ):ℂ)*Complex.I

def separatedHighResidualBDot (b a ν : ℝ) (p : BandPoint) : ℂ :=
  (separatedHighBReDot b a p:ℂ)+((p.1.1^2*highBIm b a ν p:ℝ):ℂ)*Complex.I

def separatedHighResidualCDot (b a ν : ℝ) (p : BandPoint) : ℂ :=
  (separatedHighCReDot b a p:ℂ)+((p.1.1^2*highCIm b a ν p:ℝ):ℂ)*Complex.I

def separatedHighResidualExponentDot (b a ν : ℝ) (p : BandPoint)
    (X Y θ : ℝ) : ℂ :=
  -separatedHighResidualADot b a ν p*((X^2:ℝ):ℂ)-
    separatedHighResidualBDot b a ν p*((Y^2:ℝ):ℂ)+
    separatedHighResidualCDot b a ν p*((X*Y*Real.cos θ:ℝ):ℂ)

def separatedPhysicalResidualExponentDot (b σ τ t K X Y θ : ℝ) : ℂ :=
  -(coeffA b (frequency σ τ) t-(alpha b τ t:ℂ)*Complex.I)*((K*X^2:ℝ):ℂ)-
    (coeffB b (frequency σ τ) t-(beta b τ t:ℂ)*Complex.I)*((K*Y^2:ℝ):ℂ)+
    (coeffC b (frequency σ τ) t-(gamma b τ t:ℂ)*Complex.I)*((K*X*Y*Real.cos θ:ℝ):ℂ)

theorem separatedHigh_residual_coefficients_dot {b σ q z t : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hq : 0 < q) (hz : 0 < z) (ht : 0 < t) :
    let τ := q*z
    let p : BandPoint := ((1/q,gamma b τ t),z)
    let a := σ/q
    let ν := σ*q
    let s := frequency σ τ
    (1/σ:ℝ) • (coeffA b s t-(alpha b τ t:ℂ)*Complex.I)=
      separatedHighResidualADot b a ν p ∧
    (1/σ:ℝ) • (coeffB b s t-(beta b τ t:ℂ)*Complex.I)=
      separatedHighResidualBDot b a ν p ∧
    (1/σ:ℝ) • (coeffC b s t-(gamma b τ t:ℂ)*Complex.I)=
      separatedHighResidualCDot b a ν p := by
  intro τ p a ν s
  obtain ⟨hAr,hBr,hCr⟩ := separatedHigh_real_coefficients_dot hb hσ hq hz ht
  obtain ⟨hAi,hBi,hCi⟩ := high_imaginary_residuals_exact hb hσ hq hz ht
  change (1/σ)*(coeffA b s t).re=separatedHighAReDot b a p at hAr
  change (1/σ)*(coeffB b s t).re=separatedHighBReDot b a p at hBr
  change (1/σ)*(coeffC b s t).re=separatedHighCReDot b a p at hCr
  change q^2/σ*((coeffA b s t).im-alpha b τ t)=highAIm b a ν p at hAi
  change q^2/σ*((coeffB b s t).im-beta b τ t)=highBIm b a ν p at hBi
  change q^2/σ*((coeffC b s t).im-gamma b τ t)=highCIm b a ν p at hCi
  refine ⟨?_,?_,?_⟩
  · apply Complex.ext
    · simp only [separatedHighResidualADot,Complex.smul_re,Complex.sub_re,
        Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,smul_eq_mul]
      exact hAr
    · simp only [separatedHighResidualADot,Complex.smul_im,Complex.sub_im,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,add_zero,zero_add,mul_one,Complex.add_im,smul_eq_mul]
      rw [←hAi]
      dsimp only [p]
      field_simp [hσ.ne',hq.ne']
  · apply Complex.ext
    · simp only [separatedHighResidualBDot,Complex.smul_re,Complex.sub_re,
        Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,smul_eq_mul]
      exact hBr
    · simp only [separatedHighResidualBDot,Complex.smul_im,Complex.sub_im,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,add_zero,zero_add,mul_one,Complex.add_im,smul_eq_mul]
      rw [←hBi]
      dsimp only [p]
      field_simp [hσ.ne',hq.ne']
  · apply Complex.ext
    · simp only [separatedHighResidualCDot,Complex.smul_re,Complex.sub_re,
        Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
        Complex.I_re,Complex.I_im,mul_zero,zero_mul,sub_zero,add_zero,smul_eq_mul]
      exact hCr
    · simp only [separatedHighResidualCDot,Complex.smul_im,Complex.sub_im,
        Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
        mul_zero,add_zero,zero_add,mul_one,Complex.add_im,smul_eq_mul]
      rw [←hCi]
      dsimp only [p]
      field_simp [hσ.ne',hq.ne']

/-- Exact full residual factorization into exp(q² H), not a substitute
positive Gaussian. q=1 is the compact intermediate chart as well. -/
theorem separatedHigh_residual_exponent_exact_dot {b σ q z t : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hq : 0 < q) (hz : 0 < z) (ht : 0 < t)
    (X Y θ : ℝ) :
    separatedPhysicalResidualExponentDot b σ (q*z) t (q^2/σ) X Y θ =
      ((q^2:ℝ):ℂ)*separatedHighResidualExponentDot b (σ/q) (σ*q)
        ((1/q,gamma b (q*z) t),z) X Y θ := by
  obtain ⟨hA,hB,hC⟩ := separatedHigh_residual_coefficients_dot hb hσ hq hz ht
  simp only [Complex.real_smul] at hA hB hC
  unfold separatedPhysicalResidualExponentDot separatedHighResidualExponentDot
  rw [←hA,←hB,←hC]
  push_cast
  simp only [div_eq_mul_inv]
  ring

def separatedRootQuadraticDot (X Y θ : ℝ) : ℝ :=
  X^2+Y^2+2*X*Y*Real.cos θ

theorem separatedRootQuadratic_lower_dot (X Y θ : ℝ) :
    (|X|-|Y|)^2 ≤ separatedRootQuadraticDot X Y θ := by
  have h := calc
    |X*Y*Real.cos θ| = |X*Y| * |Real.cos θ| := abs_mul _ _
    _ ≤ |X*Y| := mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    _ = |X| * |Y| := abs_mul _ _
  have h' := neg_abs_le (X*Y*Real.cos θ)
  unfold separatedRootQuadraticDot
  nlinarith only [h,h',sq_abs X,sq_abs Y]

theorem separatedRootQuadratic_nonneg_dot (X Y θ : ℝ) :
    0 ≤ separatedRootQuadraticDot X Y θ :=
  (sq_nonneg _).trans (separatedRootQuadratic_lower_dot _ _ _)

/-- Recover the exact real Gaussian from the complex exponent. -/
theorem separatedHigh_residual_real_dot (b a ν : ℝ) (p : BandPoint) (X Y θ : ℝ)
    (hb : b ≠ 0) (hd : scaledDen a p ≠ 0) :
    -(separatedHighResidualExponentDot b a ν p X Y θ).re =
      separatedRootQuadraticDot X Y θ/4+
        separatedRootQuadraticDot (highMinusRatio b p*X)
          (-highPlusRatio b p*Y) θ/(4*b*scaledDen a p) := by
  unfold separatedHighResidualExponentDot separatedHighResidualADot
    separatedHighResidualBDot separatedHighResidualCDot separatedHighAReDot
    separatedHighBReDot separatedHighCReDot separatedRootQuadraticDot
  simp only [Complex.add_re,Complex.sub_re,Complex.neg_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero]
  field_simp [hb,hd]; ring

theorem separatedRootQuadratic_ratio_dot {X Y r E : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hE : E ≤ X^2+Y^2)
    (hRatio : |Y| ≤ r * |X| ∨ |X| ≤ r * |Y|) (θ : ℝ) :
    E/2 ≤ separatedRootQuadraticDot X Y θ := by
  have habs : |X| * |Y| ≤ r*(X^2+Y^2) := by
    rcases hRatio with hy|hx
    · have h := mul_le_mul_of_nonneg_left hy (abs_nonneg X)
      have e : |X| * (r * |X|)=r*X^2 := by rw [←sq_abs X]; ring
      rw [e] at h
      nlinarith only [h,mul_nonneg hr (sq_nonneg Y)]
    · have h := mul_le_mul_of_nonneg_right hx (abs_nonneg Y)
      have e : r * |Y| * |Y|=r*Y^2 := by rw [←sq_abs Y]; ring
      rw [e] at h
      nlinarith only [h,mul_nonneg hr (sq_nonneg X)]
  have h := separatedRootQuadratic_lower_dot X Y θ
  have hR := mul_le_mul_of_nonneg_right hr' (show 0 ≤ X^2+Y^2 by positivity)
  nlinarith only [h,habs,hR,hE,sq_abs X,sq_abs Y]

/-- Separation gives a uniform strictly negative exponent H.real,
including signed X,Y in the Fourier extension. Thus q² H is a
genuine stronger high Gaussian, absorbing every fixed polynomial loss. -/
theorem separatedHigh_residual_decay_dot {b a ν : ℝ} {p : BandPoint}
    (hb : 0 < b) (hd : 0 < scaledDen a p) {X Y r E : ℝ}
    (hr : 0 ≤ r) (hr' : r ≤ 1/4) (hE : E ≤ X^2+Y^2)
    (hRatio : |Y| ≤ r * |X| ∨ |X| ≤ r * |Y|) (θ : ℝ) :
    (separatedHighResidualExponentDot b a ν p X Y θ).re ≤ -E/8 := by
  have h := separatedHigh_residual_real_dot b a ν p X Y θ hb.ne' hd.ne'
  have hQ := separatedRootQuadratic_ratio_dot hr hr' hE hRatio θ
  have hQ' := separatedRootQuadratic_nonneg_dot (highMinusRatio b p*X)
    (-highPlusRatio b p*Y) θ
  have hn : 0 ≤ separatedRootQuadraticDot (highMinusRatio b p*X)
      (-highPlusRatio b p*Y) θ/(4*b*scaledDen a p) :=
    div_nonneg hQ' (by positivity)
  linarith only [h,hQ,hn]

/-- Exponential absorption with explicit factorial constant. -/
theorem separatedPolynomial_exp_absorb_dot {δ Q : ℝ} (hδ : 0 < δ) (hQ : 0 ≤ Q)
    (m : ℕ) : Q^m*Real.exp (-δ*Q) ≤ (m.factorial:ℝ)/δ^m := by
  have h := Real.pow_div_factorial_le_exp (δ*Q) (mul_nonneg hδ.le hQ) m
  have hf : 0 < (m.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos m
  have h2 := (div_le_iff₀ hf).mp h
  rw [mul_pow] at h2
  apply (le_div_iff₀ (pow_pos hδ m)).mpr
  calc
    _ = (δ^m*Q^m)*Real.exp (-δ*Q) := by ring
    _ ≤ (Real.exp (δ*Q)*(m.factorial:ℝ))*Real.exp (-δ*Q) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (m.factorial:ℝ)*(Real.exp (δ*Q)*Real.exp (-δ*Q)) := by ring
    _ = _ := by rw [←Real.exp_add]; simp

#print axioms separatedHigh_real_coefficients_dot
#print axioms separatedHigh_residual_coefficients_dot
#print axioms separatedHigh_residual_exponent_exact_dot
#print axioms separatedRootQuadratic_lower_dot
#print axioms separatedRootQuadratic_nonneg_dot
#print axioms separatedHigh_residual_real_dot
#print axioms separatedRootQuadratic_ratio_dot
#print axioms separatedHigh_residual_decay_dot
#print axioms separatedPolynomial_exp_absorb_dot

end Wigner.Opposing.Tube
