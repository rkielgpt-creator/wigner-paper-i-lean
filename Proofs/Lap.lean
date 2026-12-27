module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SumIntegralExpDecay
public import Mathlib.Tactic

@[expose] public section

namespace Flandrin
open MeasureTheory Set Finset Real
open scoped BigOperators

noncomputable def laguerre (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (-x)^j / (j.factorial : ℝ)

/-- Signed radial eigenmode marginal, parametrized by positive rate a=1/λ.
The density below is integrated over positive radii-squared only. -/
noncomputable def radial (k : ℕ) (a u : ℝ) : ℝ :=
  (-1:ℝ)^k * a * Real.exp (-(a*u)) * laguerre k (2*a*u)

theorem gamma_moment (j : ℕ) (c : ℝ) (hc : 0 < c) :
    ∫ u : ℝ in Ioi 0, u^j * Real.exp (-(c*u)) = (j.factorial : ℝ) / c^(j+1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (show (0:ℝ) < (j:ℝ)+1 by positivity) hc
  rw [add_sub_cancel_right] at h
  simp_rw [Real.rpow_natCast] at h
  rw [h, Real.Gamma_nat_eq_factorial, ← Nat.cast_one (R:=ℝ), ← Nat.cast_add,
    Real.rpow_natCast, div_pow, Nat.cast_one, one_pow]
  ring

theorem laplace_radial (k : ℕ) (a s : ℝ) (ha : 0 < a) (hsa : 0 < a+s) :
    (∫ u : ℝ in Ioi 0, Real.exp (-(s*u)) * radial k a u) =
      (a/(a+s)) * ((a-s)/(a+s))^k := by
  let c := a+s
  let b (j : ℕ) := (-1:ℝ)^k * a * (k.choose j : ℝ) * (-2*a)^j / (j.factorial:ℝ)
  have hf (u : ℝ) : Real.exp (-(s*u))*radial k a u =
      ∑ j ∈ Finset.range (k+1), b j*(u^j*Real.exp (-(c*u))) := by
    unfold radial laguerre
    rw [← mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [show -(2*a*u)=(-2*a)*u by ring, mul_pow]
    have he : Real.exp (-(c*u)) = Real.exp (-(s*u))*Real.exp (-(a*u)) := by
      rw [← Real.exp_add]; congr 1; dsimp [c]; ring
    rw [he]
    dsimp [b]
    ring
  simp_rw [hf]
  rw [integral_finsetSum]
  · have hmoment (j : ℕ) := gamma_moment j c (show 0 < c from hsa)
    simp_rw [integral_const_mul, hmoment]
    have hcoef (j : ℕ) : b j * ((j.factorial:ℝ)/c^(j+1)) =
        ((-1:ℝ)^k * a / c) * ((-2*a/c)^j * (1:ℝ)^(k-j) * (k.choose j:ℝ)) := by
      dsimp [b]
      rw [div_pow, pow_succ]
      have hf : (j.factorial : ℝ) ≠ 0 := by positivity
      have hc : c ≠ 0 := hsa.ne'
      field_simp <;> simp
    simp_rw [hcoef]
    rw [← Finset.mul_sum, ← add_pow]
    have he : (-2*a/c+1) = -( (a-s)/c ) := by
      dsimp [c]; field_simp [hsa.ne']; ring
    rw [he, ← neg_one_mul ((a-s)/c), mul_pow]
    have hg : (-1:ℝ)^k * (-1)^k = 1 := by rw [← mul_pow]; norm_num
    dsimp [c] at *
    linear_combination (a / (a+s) * ((a-s)/(a+s))^k) * hg
  · intro j _
    apply Integrable.const_mul
    apply Integrable.of_integral_ne_zero
    rw [gamma_moment j c hsa]
    positivity

#print axioms laplace_radial
end Flandrin
