module
public import WignerSupplementGenericActualUnitScalarPrincipleDot
public import WignerSupplementActualIntrinsicChartTopologyDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Metric MeasureTheory MeasureTheory.Measure Flandrin.Graph Wigner.SupplementPV
open WignerPaperISteinStreet
open scoped Topology ContDiff ENNReal BigOperators

section Unit
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Exact author unit-amplitude scalar principle for the original
arbitrary finite-dimensional real compact parameter family.
The local analytic chart itself supplies Hausdorffness and local
compactness. No additional exposed topology, rank, scalar,
division, representation, or geometry hypothesis is required. -/
theorem oneParamGenericActualLine_unitScalar_fromChart_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) :
    PaperUnitLineScalarPrinciple C μ X := by
  let : T2Space G := paperLocalAnalyticGroupChart_t2Space_dot C
  let : LocallyCompactSpace G := paperLocalAnalyticGroupChart_locallyCompactSpace_dot C
  exact oneParamGenericActualLine_unitScalarPrinciple_dot C μ

end Unit

section Printed
variable {G E H X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The exact printed one-axis representation inequality with
an arbitrary smoothly varying amplitude on an arbitrary finite-dimensional compact real
parameter family, as the author's existing checked amplitude
transfer with the new actual unit scalar principle. This is the original finite-dimensional compact parameter scope, with no scalar input hypothesis. -/
theorem oneParamGenericActualLine_originalWeighted_fromChart_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (π : G→H≃ₗᵢ[ℂ]H) (hmul : ∀ a b x,π (a*b) x=π a (π b x))
    (hπ : ∀ x,Continuous (fun a=>π a x))
    (K : Set X) (hK : IsCompact K) (g : X→ℝ→G) (A : X→ℝ→ℂ)
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (hA : ∀ u∈K,ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ,0<r₀ ∧ ∀ J : ℕ→ℝ,∃ M : ℝ,0≤M ∧
      ∀ u∈K,∀ r : ℝ,0<r → r≤r₀→
      ∀ (s : Finset ℕ) (ψ : ℕ→ℝ→ℂ),
        (∀ i∈s,PaperDyadicBumpDot J (ψ i))→∀ (a : ℝ) (x : H),
        Integrable (fun t=>generalLineProfileDot r s ψ a (A u) t • π (g u t) x) volume ∧
        ‖representationIntegralDot volume π (g u)
          (generalLineProfileDot r s ψ a (A u)) x‖≤M*‖x‖ :=
  paper_analytic_line_from_unit C μ hμ (oneParamGenericActualLine_unitScalar_fromChart_dot C μ)
    π hmul hπ K hK g A hg hA

end Printed

#check oneParamGenericActualLine_unitScalar_fromChart_dot
#print axioms oneParamGenericActualLine_unitScalar_fromChart_dot
#check oneParamGenericActualLine_originalWeighted_fromChart_dot
#print axioms oneParamGenericActualLine_originalWeighted_fromChart_dot

end Wigner.Supplement51.Parametric
