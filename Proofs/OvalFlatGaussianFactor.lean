module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

noncomputable section
namespace Wigner.Oval
open Complex Real

def flatGaussianFactor (σ l d : ℝ) : ℝ :=
  (2*π)⁻¹ * (2*√(π*σ^2)) * Real.exp (-(l^2+d^2)/σ^2)

theorem flatGaussianFactor_pos {σ : ℝ} (hσ : 0 < σ) (l d : ℝ) :
    0 < flatGaussianFactor σ l d := by unfold flatGaussianFactor; positivity

theorem flatGaussianFactor_sq (σ l d : ℝ) :
    (flatGaussianFactor σ l d)^2 =
      flatGaussianFactor σ (l+d) 0 * flatGaussianFactor σ (l-d) 0 := by
  unfold flatGaussianFactor
  rw [mul_pow, ← Real.exp_natCast_mul]
  simp only [Nat.cast_ofNat, zero_pow (by decide : 2 ≠ 0), add_zero]
  rw [show 2 * (-(l^2+d^2)/σ^2) =
    -((l+d)^2)/σ^2 + -((l-d)^2)/σ^2 by ring, Real.exp_add]
  ring

theorem flatGaussianFactor_cancel {σ : ℝ} (hσ : 0 < σ) (l d : ℝ) {z u v : ℂ}
    (h : ‖(flatGaussianFactor σ l d : ℂ)*z‖^2 ≤
      ((flatGaussianFactor σ (l+d) 0 : ℂ)*u).re *
      ((flatGaussianFactor σ (l-d) 0 : ℂ)*v).re) :
    ‖(σ : ℂ)⁻¹*z‖^2 ≤ (((σ : ℂ)⁻¹)*u).re * (((σ : ℂ)⁻¹)*v).re := by
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (flatGaussianFactor_pos hσ l d), mul_pow, Complex.re_ofReal_mul] at h
  rw [mul_mul_mul_comm, ← flatGaussianFactor_sq] at h
  have h' := le_of_mul_le_mul_left h (pow_pos (flatGaussianFactor_pos hσ l d) _)
  simp only [← Complex.ofReal_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hσ), mul_pow, Complex.re_ofReal_mul]
  rw [mul_mul_mul_comm, ← pow_two]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

#print axioms flatGaussianFactor_cancel

end Wigner.Oval
