module
public import WignerSupplementMultivariateActualLineCompactTaggedAnalyticDataDot
public import WignerSupplementGenericParameterActualLineBodyDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV Wigner.Supplement51.Parametric
open scoped Topology

variable {G X E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- The left logarithmic velocity of the given group family with its
parameter fixed. The physical dilation uses δ·F(u,δt). -/
noncomputable def paperMultiActualIntrinsicLineVelocityDot
    (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G) (u : X) (t : ℝ) : E :=
  oneParamGenericLineBodyDot C g t u

omit [FiniteDimensional ℝ X] in
theorem paperMultiActualIntrinsicLineVelocity_analyticAt_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (K : Set X) (g : X→ℝ→G)
    (hg : PaperAnalyticGroupFamilyDot C K g) (p : X) (hp : p∈K) :
    AnalyticAt ℝ (fun q : X×ℝ => paperMultiActualIntrinsicLineVelocityDot C g q.1 q.2) (p,0) := by
  let L : (X×ℝ) →L[ℝ] (ℝ×X) :=
    (ContinuousLinearMap.snd ℝ X ℝ).prod (ContinuousLinearMap.fst ℝ X ℝ)
  have h : AnalyticAt ℝ (fun z : ℝ×X => oneParamGenericLineBodyDot C g z.1 z.2)
      (L (p,0)) :=
    oneParamGenericLine_body_analytic_dot C g p (hg.identity p hp) (hg.analytic p hp) (hg.chartLocal p hp)
  exact h.compContinuousLinearMap (u:=L)

/-- Apply the finite compact cover to the intrinsic group velocity.
The bracket is supplied separately by the group geometry. -/
theorem paperMultiActualIntrinsicLineCompactAnalyticData_dot
    (C : PaperLocalAnalyticGroupChartDot G E) (K : Set X) (g : X→ℝ→G)
    (hg : PaperAnalyticGroupFamilyDot C K g) (hK : IsCompact K)
    (B : E→L[ℝ] E→L[ℝ] E) :
    Nonempty (PaperMultiLineCompactAnalyticDataDot B (paperMultiActualIntrinsicLineVelocityDot C g) K) :=
  paperMultiLineCompactAnalyticData_exists_dot B (paperMultiActualIntrinsicLineVelocityDot C g) K hK
    (fun p hp => paperMultiActualIntrinsicLineVelocity_analyticAt_dot C K g hg p hp)

#check paperMultiActualIntrinsicLineVelocity_analyticAt_dot
#print axioms paperMultiActualIntrinsicLineVelocity_analyticAt_dot
#check paperMultiActualIntrinsicLineCompactAnalyticData_dot
#print axioms paperMultiActualIntrinsicLineCompactAnalyticData_dot

end Wigner.SupplementPV.AnalyticGerms
