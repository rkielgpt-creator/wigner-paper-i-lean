module
public import WignerSupplementGeneralAnalyticGroupInterfaceDot
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Group multiplication in the given coordinates near the identity. -/
def paperChartProduct (C : PaperLocalAnalyticGroupChartDot G E) (p : E × E) : E :=
  C.chart (C.chart.symm p.1 * C.chart.symm p.2)

/-- The group square in local coordinates. -/
def paperChartSquare (C : PaperLocalAnalyticGroupChartDot G E) (x : E) : E :=
  paperChartProduct C (x,x)

def paperTwiceLinear (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : E ≃L[ℝ] E :=
  Units.mk0 (2 : ℝ) two_ne_zero • ContinuousLinearEquiv.refl ℝ E

theorem paper_chart_identity (C : PaperLocalAnalyticGroupChartDot G E) :
    (0:E) ∈ C.chart.target ∧ C.chart.symm 0 = 1 := by
  rw [← C.chart_one]
  exact ⟨C.chart.map_source C.one_mem, C.chart.left_inv C.one_mem⟩

theorem paper_chart_square_analytic (C : PaperLocalAnalyticGroupChartDot G E) :
    AnalyticAt ℝ (paperChartSquare C) 0 := by
  have hd : AnalyticAt ℝ (fun x : E => (x,x)) 0 := analyticAt_id.prod analyticAt_id
  exact C.mul_analytic.comp (f := fun x : E => (x,x)) hd

/-- Differentiate multiplication along the two axes, where each restriction
equals the identity near zero. The diagonal then has derivative twice the identity. -/
theorem paper_chart_square_derivative (C : PaperLocalAnalyticGroupChartDot G E) :
    HasStrictFDerivAt (paperChartSquare C) (paperTwiceLinear E : E →L[ℝ] E) 0 := by
  let D := fderiv ℝ (paperChartProduct C) (0:E × E)
  have hd : HasFDerivAt (paperChartProduct C) D (0:E × E) :=
    C.mul_analytic.hasStrictFDerivAt.hasFDerivAt
  obtain ⟨ht,hzero⟩ := paper_chart_identity C
  have hi := hasFDerivAt_id (𝕜 := ℝ) (0:E)
  have hc := hasFDerivAt_const (𝕜 := ℝ) (0:E) (0:E)
  let I := ContinuousLinearMap.id ℝ E
  have hleft : D.comp (I.prod 0) = I := by
    have h := hd.comp (f := fun x => (x,0)) (0:E) (hi.prodMk hc)
    refine (h.congr_of_eventuallyEq ?_).unique hi
    filter_upwards [C.chart.open_target.mem_nhds ht] with x hx
    simp [paperChartProduct, Function.comp, hzero, C.chart.right_inv hx]
  have hright : D.comp ((0 : E →L[ℝ] E).prod I) = I := by
    have h := hd.comp (f := fun x => (0,x)) (0:E) (hc.prodMk hi)
    refine (h.congr_of_eventuallyEq ?_).unique hi
    filter_upwards [C.chart.open_target.mem_nhds ht] with x hx
    simp [paperChartProduct, Function.comp, hzero, C.chart.right_inv hx]
  have hdiag : D.comp (I.prod I) = (paperTwiceLinear E : E →L[ℝ] E) := by
    ext x
    have hl : D (x,0) = x := DFunLike.congr_fun hleft x
    have hr : D (0,x) = x := DFunLike.congr_fun hright x
    change D (x,x) = (2:ℝ) • x
    rw [show (x,x) = (x,0)+(0,x) by simp, map_add, hl, hr, two_smul]
  have h : HasFDerivAt (paperChartSquare C) (D.comp (I.prod I)) 0 :=
    hd.comp (f := fun x => (x,x)) (0:E) (hi.prodMk hi)
  rw [← hdiag, ← h.fderiv]
  exact (paper_chart_square_analytic C).hasStrictFDerivAt

#print axioms paper_chart_identity
#print axioms paper_chart_square_analytic
#print axioms paper_chart_square_derivative

end Wigner.SupplementPV
