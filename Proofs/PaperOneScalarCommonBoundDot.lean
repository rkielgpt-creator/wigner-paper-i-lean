module
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.Convex.Basic

@[expose] public section

/-! Common literal scalar Wigner interface, with no project-internal
imports. The planar and quadrics projects have colliding module
families. These definitions can be imported by each without either
project's private module names. A theorem of this interface must
ultimately be proved by the actual planar graph-to-convex estimate. -/
noncomputable section
namespace Wigner.PaperOneScalarCommon
open MeasureTheory Complex
open scoped SchwartzMap ComplexConjugate

abbrev ScalarWaveDot := Lp ℂ 2 (volume : Measure ℝ)

/-- Exact angular frequency convention h=1 printed in Paper I. -/
def scalarAngularWignerDot (u v : ℝ → ℂ) (z : ℂ) : ℂ :=
  (2*(Real.pi:ℂ)*1)⁻¹ *
    ∫ y : ℝ, Complex.exp (-((z.im*y/1 : ℝ):ℂ)*Complex.I) *
      u (z.re+y/2)*conj (v (z.re-y/2))

/-- A SINGLE constant for all planar convex regions. Region-dependent
constants in the ordinary QuadraticIntegralBound do not suffice. -/
def UniformScalarConvexDiagonalBoundDot : Prop :=
  ∃ C : ℝ, 0≤C ∧ ∀ K : Set ℂ, Convex ℝ K →
    ∀ u : 𝓢(ℝ,ℂ), ‖∫ z in K, scalarAngularWignerDot u u z‖ ≤
      C*‖u.toLp 2 (volume : Measure ℝ)‖^2

end Wigner.PaperOneScalarCommon
