module
public import HermiteLadder

@[expose] public section

/-! The exact position ladder on the physical wave functions. -/
noncomputable section
namespace Wigner.Fock
open Real

private theorem fac_step (n : ℕ) :
    (√((n+1).factorial:ℝ):ℂ) = (√((n:ℝ)+1):ℂ) * (√(n.factorial:ℝ):ℂ) := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, sqrt_mul (by positivity), Complex.ofReal_mul]

theorem hermite_scaled_ladder (h x : ℝ) (n : ℕ) :
    (√(2/h):ℂ) * x * hermite h (n+1) x =
      (√((n:ℝ)+1+1):ℂ) * hermite h (n+2) x +
      (√((n:ℝ)+1):ℂ) * hermite h n x := by
  have h₁ : (√((n+2).factorial:ℝ):ℂ) =
      (√((n:ℝ)+1+1):ℂ) * (√((n+1).factorial:ℝ):ℂ) := by
    rw [fac_step (n+1), Nat.cast_succ]
  have h₂ : (√((n:ℝ)+1):ℂ) * (√((n+1).factorial:ℝ):ℂ) =
      (n+1:ℂ) * (√(n.factorial:ℝ):ℂ) := by
    rw [fac_step n, ← mul_assoc, ← sq, ← Complex.ofReal_pow, sq_sqrt (by positivity)]
    push_cast
    rfl
  have h₃ : (√((n+2).factorial:ℝ):ℂ) * hermite h (n+2) x =
      (√(2/h):ℂ) * x * ((√((n+1).factorial:ℝ):ℂ) * hermite h (n+1) x) -
      (n+1:ℂ) * ((√(n.factorial:ℝ):ℂ) * hermite h n x) := by
    rw [hermite_rescale, hermite_rescale, hermite_rescale, packet_recurrence]
    simp only [sub_zero, Complex.ofReal_mul]
    ring
  rw [h₁, ← mul_assoc (n+1:ℂ), ← h₂] at h₃
  apply mul_left_cancel₀ (show (√((n+1).factorial:ℝ):ℂ) ≠ 0 from
    Complex.ofReal_ne_zero.mpr (by positivity))
  rw [mul_add, mul_left_comm _ (√((n:ℝ)+1+1):ℂ), ← mul_assoc (√((n:ℝ)+1+1):ℂ), h₃]
  ring

private theorem scale_inverse {h : ℝ} (hh : 0 < h) :
    (√(h/2):ℂ) * (√(2/h):ℂ) = 1 := by
  rw [← Complex.ofReal_mul, ← sqrt_mul (by positivity),
    show h/2*(2/h) = 1 by field_simp, sqrt_one, Complex.ofReal_one]

private theorem scale_coeff {h : ℝ} (hh : 0 < h) (a : ℝ) :
    (√(h/2):ℂ) * (√a:ℂ) = (√(h*a/2):ℂ) := by
  rw [← Complex.ofReal_mul, ← sqrt_mul (by positivity),
    show h/2*a = h*a/2 by ring]

theorem hermite_position {h : ℝ} (hh : 0 < h) (x : ℝ) (n : ℕ) :
    (x:ℂ) * hermite h n x =
      (√(h*((n:ℝ)+1)/2):ℂ) * hermite h (n+1) x +
      (√(h*n/2):ℂ) * hermite h (n-1) x := by
  cases n with
  | zero =>
    have he := hermite_monic hh x 1
    simp only [Nat.factorial_one, Nat.cast_one, sqrt_one, Complex.ofReal_one, one_mul,
      pow_one, Strip.monic_one] at he
    simp only [Nat.cast_zero, zero_add, mul_one, mul_zero, zero_div, sqrt_zero,
      Complex.ofReal_zero, zero_mul, add_zero, he]
    rw [← mul_assoc, ← mul_assoc, scale_inverse hh, one_mul]
  | succ m =>
    have he := congrArg (fun z : ℂ => (√(h/2):ℂ)*z) (hermite_scaled_ladder h x m)
    rw [mul_add, ← mul_assoc, ← mul_assoc, scale_inverse hh, one_mul,
      ← mul_assoc, ← mul_assoc _ (√((m:ℝ)+1):ℂ), scale_coeff hh, scale_coeff hh] at he
    simpa only [Nat.cast_succ, Nat.succ_sub_one] using he

#print axioms hermite_scaled_ladder
#print axioms hermite_position
end Wigner.Fock
