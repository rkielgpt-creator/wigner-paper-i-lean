module
public import WignerSupplementMultivariateActualLineScaledAnalyticBodyDot
public import WignerSupplementActualIntrinsicLieAlgebraDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticGerms WignerPaperISteinStreet

variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E ≃L[ℝ] (Fin m → ℝ))

/-- The chart bracket uses the existing real normed vector space. -/
@[instance_reducible] def intrinsicLineRealLieSpace :
    PaperMultiLineRealLieSpaceDot E where
  toNormedAddCommGroup := inferInstance
  toNormedSpace := inferInstance
  bracket := fun u v => oneParamActualChartBracketDot C u v
  add_lie := fun u v w => by simp only [map_add, FunLike.coe_add, Pi.add_apply]
  lie_add := fun u v w => map_add (oneParamActualChartBracketDot C u) v w
  lie_self := intrinsicChartBracket_self_dot C
  leibniz_lie := intrinsicChartBracket_leibniz_dot C
  lie_smul := fun t u v => map_smul (oneParamActualChartBracketDot C u) t v

/-- The same bracket in any fixed real coordinates, including dimension zero. -/
@[instance_reducible] def coordinateLineRealLieSpace :
    PaperMultiLineRealLieSpaceDot (Fin m → ℝ) where
  toNormedAddCommGroup := inferInstance
  toNormedSpace := inferInstance
  bracket := fun u v => oneParamActualChartCoordinateBracketDot C e u v
  add_lie := fun u v w => by simp only [map_add, FunLike.coe_add, Pi.add_apply]
  lie_add := fun u v w => map_add (oneParamActualChartCoordinateBracketDot C e u) v w
  lie_self := fun u => by
    rw [oneParamActualChartCoordinateBracket_apply_dot, intrinsicChartBracket_self_dot, map_zero]
  leibniz_lie := fun u v w => by
    have h := DFunLike.congr_fun (oneParamActualChartCoordinateBracket_commutator_dot C e u v) w
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sub, Pi.sub_apply] at h
    exact (eq_sub_iff_add_eq.mp h).symm
  lie_smul := fun t u v => map_smul (oneParamActualChartCoordinateBracketDot C e u) t v

theorem coordinateLineGradedTable
    (F : X → ℝ → Fin m → ℝ) (p : X)
    (D : PaperMultiLineLocalAnalyticDataDot (oneParamActualChartCoordinateBracketDot C e) F p)
    (u : X) (hu : u ∈ Metric.closedBall p D.radius) :
    letI : PaperMultiLineRealLieSpaceDot (Fin m → ℝ) := coordinateLineRealLieSpace C e
    gradedBracketTableDot
      (fun i : PaperMultiLineSelectedWordDot D =>
        paperMultiLinePureWordEvalDot (oneParamActualChartCoordinateBracketDot C e) F i.1 u)
      (fun i : PaperMultiLineSelectedWordDot D => (paperMultiLineWordWeightDot i.1,0))
      (fun i j k => paperMultiLineBracketCoeffDot D i j k u) := by
  let : PaperMultiLineRealLieSpaceDot (Fin m → ℝ) := coordinateLineRealLieSpace C e
  exact paperMultiLineBracketCoeff_gradedTable_dot
    (oneParamActualChartCoordinateBracketDot C e) (fun _ _ => rfl) F p D u hu

theorem coordinateLineGradedBody
    (F : X → ℝ → Fin m → ℝ) (p : X)
    (D : PaperMultiLineLocalAnalyticDataDot (oneParamActualChartCoordinateBracketDot C e) F p)
    (u : X) (δ t : ℝ) (hu : u ∈ Metric.closedBall p D.radius)
    (hδ : δ ∈ Set.Icc (0:ℝ) 1) (ht : t ∈ Metric.closedBall (0:ℝ) D.radius) :
    letI : PaperMultiLineRealLieSpaceDot (Fin m → ℝ) := coordinateLineRealLieSpace C e
    δ • F u (δ*t) =
      ∑ w : PaperMultiLineSelectedWordDot D, paperMultiLineBodyScalarCoeffDot D w ((u,δ),t) •
        gradedScaledWordDot
          (fun i : PaperMultiLineSelectedWordDot D =>
            paperMultiLinePureWordEvalDot (oneParamActualChartCoordinateBracketDot C e) F i.1 u)
          (fun i : PaperMultiLineSelectedWordDot D => (paperMultiLineWordWeightDot i.1,0)) δ 1 w := by
  let : PaperMultiLineRealLieSpaceDot (Fin m → ℝ) := coordinateLineRealLieSpace C e
  exact paperMultiLineBodyScalarCoeff_graded_exact_dot D u δ t hu hδ ht

#print axioms intrinsicLineRealLieSpace
#print axioms coordinateLineRealLieSpace
#print axioms coordinateLineGradedTable
#print axioms coordinateLineGradedBody
end Wigner.Supplement51.Parametric
