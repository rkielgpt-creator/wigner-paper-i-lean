module
public import Weyl
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Tactic

@[expose] public section

/-! # One-dimensional input to the tensor-product Schur bound -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate

def tensor (d : ℕ) (K : ℝ → ℝ → ℂ) (x y : Xspace d) : ℂ :=
  ∏ i, K (x i) (y i)

structure Datum (K : ℝ → ℝ → ℂ) (L : ℝ) : Prop where
  cont : Continuous (Function.uncurry K)
  bound : ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∀ x y, ‖K x y‖ ≤ c * Real.exp (-δ * (x^2 + y^2))
  pos : 0 < L
  eigen : ∃ w : ℝ → ℝ, Continuous w ∧ MemLp w 2 volume ∧ (∀ y, 0 < w y) ∧ ∀ y,
    Integrable (fun z => ‖∫ x, conj (K x y) * K x z‖ * w z) volume ∧
    (∫ z, ‖∫ x, conj (K x y) * K x z‖ * w z) = L * w y
  phase : ∃ f : ℝ → ℂ, Continuous f ∧ (∀ y, ‖f y‖ = 1) ∧ ∀ y z,
    (∫ x, conj (K x y) * K x z) = f y * conj (f z) * (‖∫ x, conj (K x y) * K x z‖ : ℂ)

end Flandrin.ShearSchur
