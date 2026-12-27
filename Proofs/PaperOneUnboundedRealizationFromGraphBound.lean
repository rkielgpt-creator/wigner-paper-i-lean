module
public import PaperOneActualUniformConvexQuadraticBound
public import UnboundedRealization

@[expose] public section

/-!
# The actual operator formulation of Theorem 3.1

The previously explicit QuadraticIntegralBound hypothesis is
discharged by the universal physical graph estimate and the
compact-envelope reduction. All other original geometric hypotheses
and every original operator conclusion are kept verbatim.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open Set MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped Pointwise

theorem unbounded_operator_from_actual_graph_bound_dot {K : Set ℂ} (hc : Convex ℝ K)
    (hi : (interior K).Nonempty) (hu : ¬ Bornology.IsBounded K)
    {R : ℝ} (hR : 0 < R) :
    ∃! A : WaveSpace →L[ℂ] WaveSpace, IsSelfAdjoint A ∧ RepresentsIndicator (R • K) A ∧
      (A ≤ 1 ↔ AffineSymplecticModel K) ∧
      (AffineSymplecticModel K → IsLUB (spectrum ℝ A) 1) ∧
      (¬ AffineSymplecticModel K ↔ ¬ Module.Finite ℂ (aboveOneSpectralProjectionDot A).range) :=
  unbounded_operator_of_integral_bound hc hi hu hR
    (physicalWigner_convex_quadraticIntegralBound_dot (hc.smul R))

#print axioms unbounded_operator_from_actual_graph_bound_dot
end Wigner.PaperOneSpectral
