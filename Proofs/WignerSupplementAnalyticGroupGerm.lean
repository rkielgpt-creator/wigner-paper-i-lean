module
public import WignerSupplementGeneralAnalyticGroupInterfaceDot

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric
open scoped Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A group-valued analytic curve through the identity specified only as a
germ. The local source clause makes the coordinate expression meaningful.
There is no continuity requirement away from the germ. -/
structure PaperAnalyticGroupCurveGerm
    (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G) : Prop where
  identity : g 0 = 1
  analytic : AnalyticAt ℝ (fun t => C.chart (g t)) 0
  chartLocal : ∀ᶠ t in 𝓝 (0:ℝ), g t ∈ C.chart.source

/-- Analyticity of a genuine chart expression yields continuity of the
original map throughout a neighborhood. -/
theorem paperAnalyticGroupGerm_eventually_continuousAt
    (C : PaperLocalAnalyticGroupChartDot G E) {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (f : Z → G) (z : Z)
    (ha : AnalyticAt ℝ (fun w => C.chart (f w)) z)
    (hs : ∀ᶠ w in 𝓝 z, f w ∈ C.chart.source) :
    ∀ᶠ w in 𝓝 z, ContinuousAt f w := by
  filter_upwards [ha.eventually_analyticAt, hs.eventually_nhds] with w haw hsw
  have hc : ContinuousAt (C.chart.symm ∘ (fun x => C.chart (f x))) w :=
    (C.chart.symm.continuousAt (C.chart.map_source hsw.self_of_nhds)).comp
      (f := fun y => C.chart (f y)) (x := w) haw.continuousAt
  apply hc.congr_of_eventuallyEq
  filter_upwards [hsw] with x hx
  exact (C.chart.left_inv hx).symm

/-- A globally continuous representative of the germ, agreeing with the
original curve on a full closed interval of positive radius. -/
theorem paperAnalyticGroupCurveGerm_extend
    (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G) (h : PaperAnalyticGroupCurveGerm C g) :
    ∃ (g' : ℝ → G) (R : ℝ), 0 < R ∧ PaperAnalyticGroupCurveDot C g' ∧
      ∀ t, |t| ≤ R → g' t = g t := by
  have hc := paperAnalyticGroupGerm_eventually_continuousAt C g 0 h.analytic h.chartLocal
  obtain ⟨R,hR,hcR⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hc
  have hI : ContinuousOn g (Icc (-R) R) := by
    intro t ht
    have htR : t ∈ Metric.closedBall (0:ℝ) R := by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      exact abs_le.mpr ht
    exact (hcR htR).continuousWithinAt
  obtain ⟨g',hg',he⟩ := paperAnalyticCurve_continuous_extension_dot C g R hR h.identity hI h.analytic
  exact ⟨g',R,hR,hg',he⟩

#check PaperAnalyticGroupCurveGerm
#print axioms PaperAnalyticGroupCurveGerm
#check paperAnalyticGroupGerm_eventually_continuousAt
#print axioms paperAnalyticGroupGerm_eventually_continuousAt
#check paperAnalyticGroupCurveGerm_extend
#print axioms paperAnalyticGroupCurveGerm_extend
end Wigner.SupplementPV
