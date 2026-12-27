module

public import WignerSupplementActualIntrinsicGeneralGroupProductScalarDot
public import WignerSupplementActualIntrinsicChartTopologyDot
public import Mathlib.Topology.Algebra.Group.Pointwise
public import Mathlib.Topology.Compactness.LocallyCompact
public import Mathlib.Topology.OpenPartialHomeomorph.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Flandrin.Graph MeasureTheory Set Filter
open scoped Topology ContDiff

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Exact author scalar proposition without additional topology
hypotheses: they follow from the original genuine local chart. -/
theorem intrinsicActualGeneralGroupProductScalar_fromChart_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) :
    GeneralAnalyticGroupProductScalarPrincipleDot C μ := by
  let : T2Space G := paperLocalAnalyticGroupChart_t2Space_dot C
  let : LocallyCompactSpace G := paperLocalAnalyticGroupChart_locallyCompactSpace_dot C
  exact intrinsicActualGeneralGroupProductScalarPrinciple_dot C μ

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The literal original weighted two-variable estimate in the
author's erased topology signature. The local chart supplies the
topological facts genuinely used by the intrinsic scalar proof;
no extra assumptions on the original group are exposed. -/
theorem intrinsicActualGeneralGroupOriginalWeighted_fromChart_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (π : G→H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v,π (h*k) v=π h (π k v))
    (hπ : ∀ v,Continuous (fun h=>π h v))
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    let g := fun p : ℝ×ℝ=>Y p.2*X p.1*Y p.2
    ∃ r₀ : ℝ,0<r₀ ∧ ∀ J : ℕ→ℝ,∀ A : ℝ×ℝ→ℂ,ContDiff ℝ ∞ A→
      ∃ M : ℝ,0≤M ∧ ∀ r : ℝ,0<r → r ≤ r₀→
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex→ℝ→ℂ),
      (∀ p∈s,PaperDyadicBumpDot J (ψ p)) →
      (∀ p∈s,PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ×ℝ=>paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ×ℝ,paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖≤M*‖u‖ := by
  exact general_analytic_symmetric_product_unitary_dot C μ hμ
    (intrinsicActualGeneralGroupProductScalar_fromChart_dot C μ) π hmul hπ X Y hX hY

#print axioms intrinsicActualGeneralGroupProductScalar_fromChart_dot
#print axioms intrinsicActualGeneralGroupOriginalWeighted_fromChart_dot
end Wigner.Supplement51.Parametric
