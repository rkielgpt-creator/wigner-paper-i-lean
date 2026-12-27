module
public import OvalFlatGaussianLimit
public import OvalFlatComplexGrowth

@[expose] public section

/-! The scalar determinant consequence of the physical Gaussian test. -/
noncomputable section
namespace Wigner.Oval

open Complex Real Filter Topology MeasureTheory
open scoped Topology

def flatScaledGaussianPair (k : ℕ) (A x l d σ : ℝ) : ℂ :=
  (σ : ℂ)⁻¹ * ∫ v : ℝ, flatGaussianPair (fun z => (A : ℂ)*((x : ℂ)+z)^k) l d σ v

private theorem flat_gaussian_ratio {y z l d : ℝ} (hd : |d| < l)
    (h : (√π * (Real.exp (2*l*y)/(2*l)))^2 ≤
      (√π * (Real.exp (2*(l+d)*z)/(2*(l+d)))) *
      (√π * (Real.exp (2*(l-d)*z)/(2*(l-d))))) :
    Real.exp (4*l*(y-z)) ≤ l^2/(l^2-d^2) := by
  have hp : 0 < π := Real.pi_pos
  have hl : 0 < l := (abs_nonneg _).trans_lt hd
  have h₁ : 0 < l+d := by
    linarith [neg_le_abs d]
  have h₂ : 0 < l-d := by
    linarith [le_abs_self d]
  have h₃ : 0 < l^2-d^2 := by
    rw [show l^2-d^2 = (l+d)*(l-d) by ring]
    exact mul_pos h₁ h₂
  have hr₀ : (√π * (Real.exp (2*l*y)/(2*l)))^2 =
      π * (Real.exp (4*l*y)/(4*l^2)) := by
    rw [mul_pow, Real.sq_sqrt hp.le, div_pow, ← Real.exp_natCast_mul]
    norm_num
    ring
  have hr₁ : (√π * (Real.exp (2*(l+d)*z)/(2*(l+d)))) *
      (√π * (Real.exp (2*(l-d)*z)/(2*(l-d)))) =
        π * (Real.exp (4*l*z)/(4*(l^2-d^2))) := by
    rw [mul_mul_mul_comm, ← pow_two, Real.sq_sqrt hp.le, div_mul_div_comm,
      ← Real.exp_add]
    congr 1; ring
  rw [hr₀,hr₁] at h
  have hmul := le_of_mul_le_mul_left h hp
  have hcross := (div_le_div_iff₀ (by positivity : 0 < 4*l^2)
    (by positivity : 0 < 4*(l^2-d^2))).1 hmul
  rw [show 4*l*(y-z) = 4*l*y-4*l*z by ring, Real.exp_sub]
  apply (div_le_div_iff₀ (Real.exp_pos _) h₃).2
  nlinarith only [hcross]

private theorem flat_norm_limit (l : ℝ) (w : ℂ) (hl : 0 < l) :
    ‖(√π : ℂ) * (Complex.exp (2*(l : ℂ)*w)/(2*(l : ℂ)))‖ =
      √π * (Real.exp (2*l*w.re)/(2*l)) := by
  rw [norm_mul, norm_div, Complex.norm_exp]
  have hc : (2 : ℂ) * (l : ℂ) = ((2*l : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg π),
    abs_of_pos (show 0 < 2*l by positivity)]

theorem flat_scaled_gaussian_determinant_impossible {k : ℕ} (hk : 4 ≤ k)
    {A : ℝ} (hA : 0 < A)
    (h : ∀ x d l : ℝ, |d| < l → ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ‖flatScaledGaussianPair k A x l d σ‖^2 ≤
        (flatScaledGaussianPair k A x (l+d) 0 σ).re *
        (flatScaledGaussianPair k A x (l-d) 0 σ).re) : False := by
  apply flat_spectral_ratio_impossible hA hk
  intro x d l hd
  have hl : 0 < l := (abs_nonneg _).trans_lt hd
  have h₁ : 0 < l+d := by linarith [neg_le_abs d]
  have h₂ : 0 < l-d := by linarith [le_abs_self d]
  have hleft := (tendsto_scaled_flatGaussianPair_polynomial k A x hl d).norm.pow 2
  have ht₁ := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_scaled_flatGaussianPair_polynomial k A x h₁ 0)
  have ht₂ := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_scaled_flatGaussianPair_polynomial k A x h₂ 0)
  have hlim := le_of_tendsto_of_tendsto hleft (ht₁.mul ht₂) (h x d l hd)
  rw [flat_norm_limit _ _ hl] at hlim
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hlim
  have hdiag (L : ℝ) :
      ((√π : ℂ) * (Complex.exp (2*(L : ℂ)*((A : ℂ)*(x : ℂ)^k))/(2*(L : ℂ)))).re =
        √π * (Real.exp (2*L*(A*x^k))/(2*L)) := by
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_exp, ← Complex.ofReal_div, Complex.ofReal_re]
  rw [hdiag, hdiag] at hlim
  exact flat_gaussian_ratio hd hlim

#print axioms flat_scaled_gaussian_determinant_impossible

end Wigner.Oval
