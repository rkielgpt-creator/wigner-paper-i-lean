module
public import SupplementHalfCurveDerivative

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The analytic branch through zero in a local group chart, with both
inverse laws on neighbourhoods. The hypotheses of the scalar transfer
theorem play no role here. -/
theorem paper_chart_square_inverse (C : PaperLocalAnalyticGroupChartDot G E) :
    ∃ r : E → E, r 0 = 0 ∧ AnalyticAt ℝ r 0 ∧
      (∀ᶠ x in 𝓝 (0:E), paperChartSquare C (r x) = x) ∧
      (∀ᶠ x in 𝓝 (0:E), r (paperChartSquare C x) = x) := by
  let : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hs := paper_chart_square_derivative C
  let P := hs.toOpenPartialHomeomorph (paperChartSquare C)
  have h0 : P 0 = 0 := by
    change paperChartSquare C 0 = 0
    simp [paperChartSquare, paperChartProduct, (paper_chart_identity C).2, C.chart_one]
  have hm : (0:E) ∈ P.source := hs.mem_toOpenPartialHomeomorph_source
  have ht : (0:E) ∈ P.target := h0 ▸ P.map_source hm
  have ha : AnalyticAt ℝ P.symm (P 0) :=
    P.analyticAt_symm' (i := paperTwiceLinear E) hm
      (paper_chart_square_analytic C) hs.hasFDerivAt.fderiv
  rw [h0] at ha
  refine ⟨P.symm, ?_, ha, ?_, ?_⟩
  · nth_rw 1 [← h0]
    exact P.left_inv hm
  · filter_upwards [P.open_target.mem_nhds ht] with x hx
    exact P.right_inv hx
  · filter_upwards [P.open_source.mem_nhds hm] with x hx
    exact P.left_inv hx

#print axioms paper_chart_square_inverse

/-- Local analytic square root in the original group. The left inverse
law singles out the branch near the identity. -/
theorem paper_group_square_root (C : PaperLocalAnalyticGroupChartDot G E) :
    ∃ S : G → G, S 1 = 1 ∧
      AnalyticAt ℝ (fun x => C.chart (S (C.chart.symm x))) 0 ∧
      (∀ᶠ h in 𝓝 (1:G), ContinuousAt S h) ∧
      (∀ᶠ h in 𝓝 (1:G), S h * S h = h) ∧
      (∀ᶠ h in 𝓝 (1:G), S (h*h) = h) := by
  obtain ⟨r, hr0, ha, hr, hl⟩ := paper_chart_square_inverse C
  obtain ⟨ht, hz⟩ := paper_chart_identity C
  let S := fun h : G => C.chart.symm (r (C.chart h))
  have hs : S 1 = 1 := by simp [S, C.chart_one, hr0, hz]
  have hc : Tendsto C.chart (𝓝 (1:G)) (𝓝 (0:E)) := C.chart_one ▸
    (C.chart.continuousAt C.one_mem).tendsto
  have ht' : ∀ᶠ x in 𝓝 (0:E), r x ∈ C.chart.target :=
    ha.continuousAt.preimage_mem_nhds (C.chart.open_target.mem_nhds (hr0.symm ▸ ht))
  have hcont : ∀ᶠ h in 𝓝 (1:G), ContinuousAt S h := by
    filter_upwards [C.chart.open_source.mem_nhds C.one_mem, hc.eventually ht',
      hc.eventually ha.eventually_continuousAt] with h hh hth hah
    exact (C.chart.continuousAt_symm hth).comp (f := r ∘ C.chart)
      (hah.comp (C.chart.continuousAt hh))
  refine ⟨S, hs, ha.congr ?_, hcont, ?_, ?_⟩
  · filter_upwards [C.chart.open_target.mem_nhds ht, ht'] with x hx hx'
    simp [S, C.chart.right_inv hx, C.chart.right_inv hx']
  · have hmul := hcont.self_of_nhds.mul hcont.self_of_nhds
    have h1 : S 1 * S 1 ∈ C.chart.source := by simpa [hs] using C.one_mem
    filter_upwards [C.chart.open_source.mem_nhds C.one_mem, hc.eventually hr,
      hmul.preimage_mem_nhds (C.chart.open_source.mem_nhds h1)] with h hh he hh'
    exact C.chart.injOn hh' hh he
  · filter_upwards [C.chart.open_source.mem_nhds C.one_mem, hc.eventually hl] with h hh he
    simp only [paperChartSquare, paperChartProduct, C.chart.left_inv hh] at he
    exact (congrArg C.chart.symm he).trans (C.chart.left_inv hh)

#print axioms paper_group_square_root

end Wigner.SupplementPV
