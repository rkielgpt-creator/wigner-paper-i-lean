module
public import PaperOneScalarCommonBoundDot
public import UnboundedRepresentative
public import RidgeSlice

@[expose] public section

/-! Exact planar-side adapter. It converts the actual scalar h=1
Wigner-Lp uniform estimate into the project-neutral literal
Schwartz proposition. This module does NOT prove the analytic
uniform estimate, which is the graph team's separate input. -/
noncomputable section
namespace Wigner.PaperOneSpectral
open MeasureTheory Complex Wigner.Fock
open Wigner.PaperOneScalarCommon
open scoped SchwartzMap ComplexConjugate

theorem planar_wigner_common_dot (u v : 𝓢(ℝ,ℂ)) (z : ℂ) :
    wignerLp 1 (u.toLp 2) (v.toLp 2) z =
      scalarAngularWignerDot u v z := by
  rw [wignerLp_schwartz] <;> rfl

theorem common_scalar_convex_bound_from_planar_dot
    (h : ∃ C : ℝ, 0≤C ∧ ∀ K : Set ℂ, Convex ℝ K →
      ∀ u : 𝓢(ℝ,ℂ), ‖∫ z in K, wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C*‖u.toLp 2 (volume : Measure ℝ)‖^2) :
    UniformScalarConvexDiagonalBoundDot := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨C,hC,?_⟩
  intro K hK u
  simpa only [planar_wigner_common_dot] using h K hK u

#print axioms planar_wigner_common_dot
#print axioms common_scalar_convex_bound_from_planar_dot
end Wigner.PaperOneSpectral
