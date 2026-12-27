module
public import FixedCountTensor
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

/-! # Exact oscillator coefficients and the sign in the scalar reduction

The identity holds for empty as well as nonempty products and for arbitrary
real row entries. Nonnegativity first enters in the scalar estimate.
-/
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open Complex MeasureTheory Matrix
open scoped Matrix ComplexConjugate

def coeff (k : ℕ) (s : ℝ) : ℂ := (1 + s * I)^k / (1 - s * I)^(k+1)

def level (k : ℕ) : ℝ := 2*k + 1

theorem level_ge_one (k : ℕ) : 1 ≤ level k := by unfold level; simp

theorem one_add_mul_I (s : ℝ) :
    1 + s * I = exp (↑(Real.log (1+s^2)/2) + ↑(Real.arctan s) * I) := by
  have hs : 0 < 1+s^2 := by positivity
  have hr := Real.sqrt_pos.mpr hs
  have hn : (↑(Real.sqrt (1+s^2)) : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [exp_add, ← ofReal_exp, ← Real.log_sqrt hs.le, Real.exp_log hr,
      exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan,
      ofReal_div, ofReal_div, ofReal_one]
  field_simp

theorem one_sub_mul_I (s : ℝ) :
    1 - s * I = exp (↑(Real.log (1+s^2)/2) - ↑(Real.arctan s) * I) := by
  simpa only [ofReal_neg, neg_mul, ← sub_eq_add_neg, neg_sq, Real.arctan_neg] using
    one_add_mul_I (-s)

theorem coeff_exp (k : ℕ) (s : ℝ) :
    coeff k s = exp (↑(-Real.log (1+s^2)/2) + ↑(level k * Real.arctan s) * I) := by
  rw [coeff,one_add_mul_I,one_sub_mul_I,← exp_natCast_mul,← exp_natCast_mul,← exp_sub]
  congr 1
  unfold level
  push_cast
  ring

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

def Z (y : ρ → ℝ) : ℝ := ∑ j, Real.log (1 + y j ^ 2)

def Ψ (p : ℝ) (E y : ρ → ℝ) : ℝ := p + ∑ j, E j * (y j - Real.arctan (y j))

def slope (a : ρ → ι → ℝ) (E : ρ → ℝ) : ι → ℝ := ∑ j, E j • a j

def rows (a : ρ → ι → ℝ) (t : ι → ℝ) (j : ρ) : ℝ := a j ⬝ᵥ t

theorem slope_dot (a : ρ → ι → ℝ) (E : ρ → ℝ) (t : ι → ℝ) :
    slope a E ⬝ᵥ t = ∑ j, E j * rows a t j := by
  simp only [slope, rows, sum_dotProduct, smul_dotProduct, smul_eq_mul]

theorem product_exp (k : ρ → ℕ) (y : ρ → ℝ) (p : ℝ) :
    (∏ j, coeff (k j) (y j)) * exp (-↑p * I) =
      exp (↑(∑ j, level (k j) * y j) * I) *
        exp (↑(-Z y/2) - ↑(Ψ p (level ∘ k) y) * I) := by
  simp_rw [coeff_exp]
  rw [← exp_sum, ← exp_add, ← exp_add]
  congr 1
  have h₁ : ∑ j, -Real.log (1 + y j^2)/2 = -Z y/2 := by
    simp only [Z, ← Finset.sum_div, Finset.sum_neg_distrib]
  have h₂ : (∑ j, level (k j) * Real.arctan (y j)) - p =
      (∑ j, level (k j) * y j) - Ψ p (level ∘ k) y := by
    simp only [Ψ,Function.comp_apply,mul_sub,Finset.sum_sub_distrib]
    ring
  rw [Finset.sum_add_distrib, ← ofReal_sum, ← Finset.sum_mul,
    ← ofReal_sum, h₁, sub_eq_iff_eq_add.mp h₂]
  push_cast
  ring

theorem product_rows (k : ρ → ℕ) (a : ρ → ι → ℝ) (t : ι → ℝ) (p : ℝ) :
    (∏ j, coeff (k j) (a j ⬝ᵥ t)) * exp (-↑p * I) =
      exp (↑(slope a (level ∘ k) ⬝ᵥ t) * I) *
        exp (↑(-Z (rows a t)/2) - ↑(Ψ p (level ∘ k) (rows a t)) * I) := by
  rw [slope_dot]
  exact product_exp k (rows a t) p

#print axioms coeff_exp
#print axioms product_rows
end Flandrin.FixedCount.Oscillator
