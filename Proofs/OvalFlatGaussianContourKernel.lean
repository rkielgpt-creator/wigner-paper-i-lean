module
public import OvalFlatGaussianWigner

@[expose] public section

/-! The factorization matching the Gaussian contour integral. -/
noncomputable section
namespace Wigner.Oval

open Complex Wigner.Fock

theorem flatGaussian_wigner_contour {σ : ℝ} (hσ : 0 < σ) (x l d v p : ℝ) :
    wigner 1 (flatGaussian (σ^2) x (l+d)) (flatGaussian (σ^2) x (l-d)) (x+v) p =
      ((2*(Real.pi : ℂ))⁻¹ * (2*(Real.sqrt (Real.pi*σ^2) : ℂ)) *
        Complex.exp (-((l : ℂ)^2+(d : ℂ)^2)/(σ : ℂ)^2)) *
      Complex.exp (-(((v : ℂ)-(d : ℂ)*Complex.I)/(σ : ℂ))^2) *
      Complex.exp (2*(l : ℂ)*p-(σ : ℂ)^2*(p : ℂ)^2) := by
  have hs : (σ : ℂ) ≠ 0 := ofReal_ne_zero.mpr hσ.ne'
  have hexp :
      -(v : ℂ)^2/(σ : ℂ)^2 + 2*(d : ℂ)*v*Complex.I/(σ : ℂ)^2
          - ((l : ℂ)-(σ : ℂ)^2*p)^2/(σ : ℂ)^2 =
        -((l : ℂ)^2+(d : ℂ)^2)/(σ : ℂ)^2
          + -(((v : ℂ)-(d : ℂ)*Complex.I)/(σ : ℂ))^2
          + (2*(l : ℂ)*p-(σ : ℂ)^2*(p : ℂ)^2) := by
    rw [div_pow, sub_sq (v : ℂ), mul_pow, Complex.I_sq]
    field_simp
    ring
  rw [flatGaussian_wigner (pow_pos hσ _)]
  simp only [ofReal_add, ofReal_pow, add_sub_cancel_left]
  rw [hexp, Complex.exp_add, Complex.exp_add]
  ac_rfl

#print axioms flatGaussian_wigner_contour

end Wigner.Oval
