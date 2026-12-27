module
public import ExteriorGaussian

@[expose] public section

/-! Gaussian moments in the physical normalization of the oval comparison. -/
noncomputable section
namespace Wigner.Oval
open MeasureTheory Real

variable {h : ℝ} (hh : 0 < h)

include hh in
theorem heat_moment_integrable (n : ℕ) :
    Integrable (fun t : ℝ => t ^ n * heat h t) := by
  have hi := integrable_rpow_mul_exp_neg_mul_sq (inv_pos.mpr hh)
    (show (-1 : ℝ) < (n : ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n])
  simp only [Real.rpow_natCast] at hi
  simpa only [heat, mul_left_comm (√(π*h))⁻¹] using hi.const_mul (√(π*h))⁻¹

include hh in
/-- Integrate the derivative of the monomial of degree n+1 against the heat kernel. -/
theorem heat_moment_step (n : ℕ) :
    (∫ t : ℝ, t ^ (n + 2) * heat h t) =
      (h * ((n : ℝ) + 1) / 2) * ∫ t : ℝ, t ^ n * heat h t := by
  have hi := (heat_moment_integrable hh n).const_mul ((n : ℝ) + 1)
  have hj := (heat_moment_integrable hh (n+2)).const_mul (2/h)
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ (n+1) * heat h t)
        (((n : ℝ) + 1) * (x ^ n * heat h x) - (2/h) * (x ^ (n+2) * heat h x)) x := by
    have he := ((((hasDerivAt_id x).pow 2).const_mul (-h⁻¹)).exp).const_mul (√(π*h))⁻¹
    convert! ((hasDerivAt_id x).pow (n+1)).mul he using 1
    simp only [heat, id_eq, Pi.pow_apply, Nat.cast_add_one, Nat.add_sub_cancel,
      Nat.reduceSub, pow_one]
    ring
  have hz := integral_eq_zero_of_hasDerivAt_of_integrable hd (hi.sub hj)
    (heat_moment_integrable hh (n+1))
  rw [integral_sub hi hj, integral_const_mul, integral_const_mul] at hz
  field_simp at hz
  linarith

include hh in
theorem heat_second_moment : (∫ t : ℝ, t ^ 2 * heat h t) = h / 2 := by
  simpa only [pow_zero, one_mul, Nat.cast_zero, zero_add, mul_one, heat_mass hh] using
    heat_moment_step hh 0

include hh in
/-- The even moment bound used for the coherent Taylor remainder. -/
theorem heat_even_moment_le (l : ℕ) :
    (∫ t : ℝ, t ^ (2*l) * heat h t) ≤ (h * l) ^ l := by
  induction l with
  | zero => simp [heat_mass hh]
  | succ l ih =>
    rw [Nat.mul_succ, heat_moment_step hh, pow_succ', Nat.cast_add_one]
    refine (mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_
    apply mul_le_mul
    · push_cast
      nlinarith
    · exact pow_le_pow_left₀ (by positivity) (by nlinarith) _
    · positivity
    · positivity

#print axioms heat_moment_integrable
#print axioms heat_moment_step
#print axioms heat_second_moment
#print axioms heat_even_moment_le
end Wigner.Oval
