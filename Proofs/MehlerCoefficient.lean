module
public import FockCoefficient
public import MehlerEstimate

@[expose] public section

/-!
# Two-parameter Mehler bound for normalized Hermite coefficients

Write w = √(2/h) (q+ip).  The m-th derivative in v at zero of
exp(-‖w‖²/2 + conj(w) u + w v - u v) is the function column w m.
Extracting the Taylor coefficient in u and including the factorials
gives the coefficient in the normalization of the planar Weyl formula.
The proof below uses the Gaussian norm of a Taylor coefficient, without
assuming the two-parameter Mehler series identity.
-/

noncomputable section

namespace Wigner.Fock

open Complex Real
open scoped ComplexConjugate
open Wigner.Strip

def column (w : ℂ) (m : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-((‖w‖ ^ 2 / 2 : ℝ) : ℂ) + conj w * z) * (w-z) ^ m

theorem column_entire (w : ℂ) (m : ℕ) : Differentiable ℂ (column w m) := by
  unfold column
  fun_prop

theorem column_norm_sq (w z : ℂ) (m : ℕ) :
    ‖column w m z‖ ^ 2 =
      Real.exp (-‖w‖ ^ 2 + 2 * (conj w * z).re) * (‖w-z‖ ^ 2) ^ m := by
  unfold column
  rw [norm_mul, norm_pow, mul_pow, Complex.norm_exp, sq, ← Real.exp_add, ← pow_mul,
    Nat.mul_comm m 2, pow_mul]
  simp only [add_re, neg_re, ofReal_re]
  congr 2
  ring

theorem inv_sub_pos {X Y : ℝ} (hX : 0 < X) (hXY : X*Y < 1) : 0 < X⁻¹ - Y := by
  rw [sub_pos, ← one_div, lt_div_iff₀ hX, mul_comm]
  exact hXY

theorem complete_square {X Y : ℝ} (hX : 0 < X) (hXY : X*Y < 1) (w z : ℂ) :
    (-‖w‖ ^ 2 + 2 * (conj w * z).re) + Y * ‖w-z‖ ^ 2 + -X⁻¹ * ‖z‖ ^ 2 =
      -‖w‖ ^ 2 * pair X Y + -(X⁻¹-Y) * ‖z - (((1-Y)/(X⁻¹-Y) : ℝ) : ℂ) * w‖ ^ 2 := by
  have hb := inv_sub_pos hX hXY
  have hd : 0 < 1-X*Y := sub_pos.mpr hXY
  have hdiv : (1-Y)/(X⁻¹-Y) = (1-Y)*X/(1-X*Y) := by
    apply (div_eq_div_iff hb.ne' hd.ne').mpr
    field_simp
  rw [hdiv]
  unfold pair
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, conj_re, conj_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero]
  field_simp [show 1 - Y * X ≠ 0 by rw [mul_comm]; exact hd.ne']
  ring

theorem column_majorant {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hXY : X*Y < 1)
    (m : ℕ) (w z : ℂ) :
    Y ^ m / m.factorial * ‖column w m z‖ ^ 2 * Real.exp (-X⁻¹ * ‖z‖ ^ 2) ≤
      Real.exp (-‖w‖ ^ 2 * pair X Y) *
        Real.exp (-(X⁻¹-Y) * ‖z - (((1-Y)/(X⁻¹-Y) : ℝ) : ℂ) * w‖ ^ 2) := by
  rw [column_norm_sq, ← Real.exp_add, ← complete_square hX hXY,
    Real.exp_add (_ + Y * ‖w-z‖ ^ 2), Real.exp_add _ (Y * ‖w-z‖ ^ 2)]
  have he := Real.pow_div_factorial_le_exp (Y * ‖w-z‖ ^ 2) (by positivity) m
  rw [mul_pow] at he
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  have hs := mul_le_mul_of_nonneg_left he (Real.exp_pos (-‖w‖ ^ 2 + 2 * (conj w * z).re)).le
  apply le_trans _ hs
  exact le_of_eq (by ring)

/-- Squared norm of the normalized coefficient times both Mehler weights. -/
theorem mehler_one {X Y : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hXY : X*Y < 1)
    (w : ℂ) (n m : ℕ) :
    (1-X*Y) * (‖coeff (column w m) n‖ ^ 2 * n.factorial / m.factorial) *
      (X ^ n * Y ^ m) ≤ Real.exp (-‖w‖ ^ 2 * pair X Y) := by
  have H := weighted_coeff (column_entire w m) n
    (show 0 ≤ Y ^ m / (m.factorial : ℝ) by positivity)
    (Real.exp_pos (-‖w‖ ^ 2 * pair X Y)) (inv_pos.mpr hX) (inv_sub_pos hX hXY)
    ((((1-Y)/(X⁻¹-Y) : ℝ) : ℂ) * w) (column_majorant hX hY hXY m w)
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at H
  apply le_trans _ H
  rw [pow_succ]
  field_simp
  exact le_of_eq (by ring)

#print axioms mehler_one

end Wigner.Fock
