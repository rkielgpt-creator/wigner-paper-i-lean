module
public import HermiteProducts
public import HermiteTransform

@[expose] public section

/-!
# Physical Hermites, their ladder and the monic Hermite comparison

Differentiate the packet's first-order equation to obtain the recurrence.
The PR's monic polynomial product estimate then applies to the physical
functions with the same positive Planck parameter.
-/
noncomputable section
namespace Wigner.Fock
open Real Wigner.Strip

theorem packet_deriv (h x : ℝ) :
    deriv (packet h x) = fun u => (((√(2/h)*x : ℝ):ℂ) - u) * packet h x u := by
  funext u
  have hd := (((((hasDerivAt_id' u).const_mul ((√(2/h)*x : ℝ):ℂ)).const_add
    ((-(x^2/(2*h)) : ℝ) : ℂ)).sub (((hasDerivAt_id' u).pow 2).div_const 2)).cexp).deriv
  unfold packet
  refine hd.trans ?_
  simp only [Pi.pow_apply, Pi.sub_apply]
  ring

theorem packet_recurrence (h x : ℝ) (n : ℕ) :
    iteratedDeriv (n+2) (packet h x) = fun u =>
      (((√(2/h)*x : ℝ):ℂ) - u) * iteratedDeriv (n+1) (packet h x) u -
        (n+1:ℂ) * iteratedDeriv n (packet h x) u := by
  have H (m : ℕ) (u : ℂ) :=
    ((ContDiff.differentiable_iteratedDeriv m ((packet_entire h x).contDiff (n := ⊤))
      (by simp)) u).hasDerivAt
  have ha (u : ℂ) := (hasDerivAt_id' u).const_sub ((√(2/h)*x : ℝ):ℂ)
  induction n with
  | zero =>
    funext u
    rw [iteratedDeriv_succ, iteratedDeriv_one, packet_deriv]
    refine ((ha u).mul ((packet_entire h x) u).hasDerivAt).deriv.trans ?_
    simp only [iteratedDeriv_zero, packet_deriv, Nat.cast_zero]
    ring
  | succ n ih =>
    funext u
    conv_lhs => rw [iteratedDeriv_succ, ih]
    refine (((ha u).mul (H (n+1) u)).sub ((H n u).const_mul (n+1:ℂ))).deriv.trans ?_
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, Nat.cast_succ]
    ring

theorem packet_monic {h : ℝ} (hh : 0 < h) (x : ℝ) (n : ℕ) :
    iteratedDeriv n (packet h x) 0 =
      ((√(2/h):ℂ)^n * ((monic h x n:ℝ):ℂ)) * packet h x 0 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [monic_zero]
  | one => simp [monic_one, packet_deriv]
  | more n h₀ h₁ =>
    rw [packet_recurrence]
    dsimp only
    rw [h₀, h₁, sub_zero, monic_step]
    have ht : (√(2/h):ℂ)^2 = 2/h := by
      exact_mod_cast (sq_sqrt (show 0 ≤ 2/h by positivity))
    rw [pow_add _ n 2, pow_succ]
    push_cast
    have he (a b p m q : ℂ) : a*b*(p*a*m*q) = p*a^2*b*m*q := by ring
    rw [he, ht]
    have hh' := Complex.ofReal_ne_zero.mpr hh.ne'
    field_simp

theorem hermite_rescale (h x : ℝ) (n : ℕ) :
    (√(n.factorial:ℝ):ℂ) * hermite h n x =
      ((√(√(π*h)):ℂ))⁻¹ * iteratedDeriv n (packet h x) 0 := by
  have hne : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have he : (√(n.factorial:ℝ):ℂ)^2 = n.factorial := by
    exact_mod_cast (sq_sqrt (show 0 ≤ (n.factorial:ℝ) by positivity))
  rw [hermite, coeff, Complex.ofReal_div, div_eq_mul_inv, ← mul_assoc, ← mul_assoc, ← sq, he]
  field_simp

theorem hermite_monic {h : ℝ} (hh : 0 < h) (x : ℝ) (n : ℕ) :
    (√(n.factorial:ℝ):ℂ) * hermite h n x =
      ((√(2/h):ℂ)^n * ((monic h x n:ℝ):ℂ)) * hermite h 0 x := by
  rw [hermite_rescale, packet_monic hh, hermite_zero_eq]
  simp only [packet, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_div, sub_zero]
  ring

def realRoot : SquareRoot ℝ where
  root := Real.sqrt
  positive _ := Real.sqrt_nonneg _
  square := Real.mul_self_sqrt

theorem hermite_monic_bound {h x : ℝ} {n : ℕ} (hh : 0 < h) (hx : 0 < x)
    (hcut : 2*(n:ℝ)*h ≤ x*x) :
    (√(2/h))^n * finiteProduct (realRoot.larger h x) n * ‖hermite h 0 x‖ ≤
      √(n.factorial:ℝ) * ‖hermite h n x‖ := by
  obtain ⟨hp,hm⟩ := realRoot.monic_product hx hh.le hcut
  have he := congrArg norm (hermite_monic hh x n)
  rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg (sqrt_nonneg _),
    Complex.norm_of_nonneg (sqrt_nonneg _), Complex.norm_of_nonneg (hp.le.trans hm)] at he
  rw [he]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity)) (norm_nonneg _)

#print axioms packet_recurrence
#print axioms hermite_monic
#print axioms hermite_monic_bound
end Wigner.Fock
