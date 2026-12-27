module
public import PaperOneUniformConvexQuadraticBound
public import PaperOneTrapassoSmoothGraphBound

@[expose] public section

/-!
# Exact uniform physical convex-region constant

Consume the separate actual smooth graph analytic result with precisely
its literal diagonal Wigner integral and constant. This supplies one
constant for all convex planar regions and all Schwartz tests; it is
not merely a family of existential region-dependent constants.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open Real Set MeasureTheory Wigner.Fock Wigner.NegativeCorrection Wigner.PaperOneTrapasso
open scoped SchwartzMap ContDiff

theorem actual_smooth_subgraph_bound_interface_dot :
    C2EntireGraphSubgraphQuadraticBoundDot smoothSubgraphConstantDot := by
  constructor
  · intro f hf hCv u
    exact physicalWigner_smooth_subgraph_diagonal_bound_dot f hf (Or.inl hCv) u
  · intro f hf hCc u
    exact physicalWigner_smooth_subgraph_diagonal_bound_dot f hf (Or.inr hCc) u

theorem physicalWigner_convex_diagonal_uniform_explicit_dot
    (K : Set ℂ) (hK : Convex ℝ K) (u : 𝓢(ℝ,ℂ)) :
    ‖∫ z in K,wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
      (2*smoothSubgraphConstantDot+3)*‖u.toLp 2 (volume : Measure ℝ)‖^2 :=
  convex_quadratic_bound_uniform_of_C2_graph_dot smoothSubgraphConstant_nonneg_dot
    actual_smooth_subgraph_bound_interface_dot K hK u

/-- One nonnegative numerical constant, independent of the region.
This is the input for the general one-dimensional opposing-cut bound. -/
theorem physicalWigner_convex_diagonal_uniform_dot :
    ∃ C : ℝ, 0≤C ∧ ∀ (K : Set ℂ), Convex ℝ K → ∀ u : 𝓢(ℝ,ℂ),
      ‖∫ z in K,wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C*‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  refine ⟨2*smoothSubgraphConstantDot+3, by linarith [smoothSubgraphConstant_nonneg_dot],?_⟩
  exact physicalWigner_convex_diagonal_uniform_explicit_dot

/-- The author's literal predicate for each region now follows from
the single uniform constant. -/
theorem physicalWigner_convex_quadraticIntegralBound_dot {K : Set ℂ}
    (hK : Convex ℝ K) : QuadraticIntegralBound K := by
  obtain ⟨C,hC,h⟩ := physicalWigner_convex_diagonal_uniform_dot
  exact ⟨C,hC,h K hK⟩

#print axioms actual_smooth_subgraph_bound_interface_dot
#print axioms physicalWigner_convex_diagonal_uniform_explicit_dot
#print axioms physicalWigner_convex_diagonal_uniform_dot
#print axioms physicalWigner_convex_quadraticIntegralBound_dot
end Wigner.PaperOneSpectral
