module
public import PaperOneSmoothGraphBound

@[expose] public section

/-!
# The same constant bounds every convex region

Expose the uniform conclusion of the existing compact/closed vertical
envelope reduction, rather than only the per-region existential
QuadraticIntegralBound predicate. The genuine smooth entire graph
estimate remains an explicit hypothesis here. The constant 2C+3 is
the already proved 2(C+1)+1 from the two graph orientations and
the exact position slab, independent of K and of the Schwartz test.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open Real Set MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped SchwartzMap

theorem convex_quadratic_bound_uniform_of_C2_graph_dot {C : ℝ} (hC : 0≤C)
    (hSmooth : C2EntireGraphSubgraphQuadraticBoundDot C) :
    ∀ (K : Set ℂ), Convex ℝ K → ∀ u : 𝓢(ℝ,ℂ),
      ‖∫ z in K,wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        (2*C+3)*‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  intro K hK u
  have hae : closure K =ᵐ[volume] K :=
    closure_ae_eq_of_null_frontier (hK.addHaar_frontier volume)
  have he : (∫ z in closure K,wignerLp 1 (u.toLp 2) (u.toLp 2) z) =
      ∫ z in K,wignerLp 1 (u.toLp 2) (u.toLp 2) z :=
    setIntegral_congr_set hae
  rw [← he]
  calc
    _ ≤ (2*(C+1)+1)*‖u.toLp 2 (volume : Measure ℝ)‖^2 :=
      closedConvex_quadratic_bound_dot (by linarith : 0≤C+1)
        (entireConvexGraphBound_of_strict_subgraph_dot
          (entireGraphSubgraphBound_of_C2_dot hSmooth)) isClosed_closure hK.closure u
    _ = _ := by ring

#print axioms convex_quadratic_bound_uniform_of_C2_graph_dot
end Wigner.PaperOneSpectral
