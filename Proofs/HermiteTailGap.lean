module
public import HermiteMoments

@[expose] public section

/-! Turning a finite moment gap into a lower bound on the physical tail. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set

def hermiteTail (h : ℝ) (n : ℕ) (R : ℝ) : ℝ :=
  ∫ x : ℝ in {x : ℝ | R < |x|}, ‖hermite h n x‖^2

private theorem moment_compare {h : ℝ} (hh : 0 < h) (n m : ℕ)
    (R : ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (2*a*b) * hermiteMoment h n m ≤ (2*a*b) * (R^2)^m +
      a^2 * hermiteMoment h n (2*m) + b^2 * hermiteTail h n R := by
  let P := fun x : ℝ => ‖hermite h n x‖^2
  let S := {x : ℝ | R < |x|}
  have hs : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  have hp : Integrable P := integrable_of_integral_eq_one (hermite_mass hh n)
  have h₁ := (moment_integrable hh n m).const_mul (2*a*b)
  have h₂ := hp.const_mul (2*a*b*(R^2)^m)
  have h₃ := (moment_integrable hh n (2*m)).const_mul (a^2)
  have h₄ := (hp.indicator hs).const_mul (b^2)
  have hi := integral_mono h₁ ((h₂.add h₃).add h₄)
  have point (x : ℝ) :
      2*a*b*((x^2)^m*P x) ≤ 2*a*b*(R^2)^m*P x + a^2*((x^2)^(2*m)*P x) +
        b^2*S.indicator P x := by
    have hx : 0 ≤ P x := sq_nonneg _
    by_cases he : x ∈ S
    · rw [indicator_of_mem he, Nat.mul_comm 2 m, pow_mul]
      linarith only [mul_nonneg (sq_nonneg (a*(x^2)^m-b)) hx,
        show 0 ≤ 2*a*b*(R^2)^m*P x by positivity]
    · rw [indicator_of_notMem he, mul_zero, add_zero]
      have hr : |x| ≤ R := le_of_not_gt he
      have hu := pow_le_pow_left₀ (abs_nonneg _) hr 2
      rw [sq_abs] at hu
      have hw := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg x) hu m)
          (show 0 ≤ 2*a*b by positivity)) hx
      exact (by simpa only [mul_assoc] using hw :
        2*a*b*((x^2)^m*P x) ≤ 2*a*b*(R^2)^m*P x).trans (le_add_of_nonneg_right (by positivity))
  specialize hi point
  rw [integral_add' (h₂.add h₃) h₄, integral_add' h₂ h₃,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_indicator hs, show (∫ x, P x) = 1 from hermite_mass hh n, mul_one] at hi
  exact hi

theorem tail_from_moment {h : ℝ} (hh : 0 < h) (n m : ℕ) (R : ℝ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hlo : (R^2)^m + a ≤ hermiteMoment h n m)
    (hhi : hermiteMoment h n (2*m) ≤ b) :
    a^2 ≤ b * hermiteTail h n R := by
  apply (mul_le_mul_iff_of_pos_left hb).mp
  linarith only [moment_compare hh n m R ha hb.le,
    mul_le_mul_of_nonneg_left hlo (show 0 ≤ 2*a*b by positivity),
    mul_le_mul_of_nonneg_left hhi (sq_nonneg a)]

#print axioms tail_from_moment
end Wigner.Fock
