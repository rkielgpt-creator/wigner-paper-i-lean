module
public import SupplementHalfCurveInverse

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous representative of the local analytic half-curve. Clipping
outside a compact interval preserves the square identity on the whole interval. -/
theorem paper_curve_half (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → G)
    (hg : PaperAnalyticGroupCurveDot C g) :
    ∃ Y : ℝ → G, PaperAnalyticGroupCurveDot C Y ∧
      ∃ R : ℝ, 0 < R ∧ ∀ t, |t| ≤ R → Y t * Y t = g t := by
  obtain ⟨S, h1, ha, hc, hs, _⟩ := paper_group_square_root C
  have ht : Tendsto g (𝓝 0) (𝓝 1) := hg.identity ▸ hg.continuous.continuousAt.tendsto
  have hag : AnalyticAt ℝ (fun t => C.chart (S (g t))) 0 := by
    have hz : C.chart (g 0) = 0 := by rw [hg.identity, C.chart_one]
    have ha' : AnalyticAt ℝ (fun x => C.chart (S (C.chart.symm x))) (C.chart (g 0)) := by
      rwa [hz]
    refine (ha'.comp (f := fun t => C.chart (g t)) hg.analytic).congr ?_
    filter_upwards [ht.eventually (C.chart.open_source.mem_nhds C.one_mem)] with t h
    simp only [Function.comp_apply, C.chart.left_inv h]
  have hboth : ∀ᶠ t in 𝓝 (0:ℝ), ContinuousAt S (g t) ∧ S (g t) * S (g t) = g t :=
    ht.eventually (hc.and hs)
  obtain ⟨R,hR,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hboth
  have hmem (t : ℝ) (h : |t| ≤ R) : t ∈ closedBall (0:ℝ) R := by
    simpa [Metric.mem_closedBall, Real.dist_eq] using h
  have hcont : ContinuousOn (fun t => S (g t)) (Icc (-R) R) := by
    intro t h
    exact ((hb (hmem t (abs_le.mpr h))).1.comp hg.continuous.continuousAt).continuousWithinAt
  obtain ⟨Y,hY,hYg⟩ := paperAnalyticCurve_continuous_extension_dot C (S ∘ g) R hR
    (by simp [hg.identity,h1]) hcont hag
  refine ⟨Y,hY,R,hR,?_⟩
  intro t h
  rw [hYg t h]
  exact (hb (hmem t h)).2

/-- Uniqueness as a germ only requires continuity at the identity. -/
theorem paper_curve_half_unique (C : PaperLocalAnalyticGroupChartDot G E) (Y Z : ℝ → G)
    (hY : ContinuousAt Y 0) (hZ : ContinuousAt Z 0) (hY0 : Y 0 = 1) (hZ0 : Z 0 = 1)
    (h : ∀ᶠ t in 𝓝 0, Y t * Y t = Z t * Z t) : Y =ᶠ[𝓝 0] Z := by
  obtain ⟨S, _, _, _, _, hl⟩ := paper_group_square_root C
  have htY : Tendsto Y (𝓝 0) (𝓝 1) := hY0 ▸ hY.tendsto
  have htZ : Tendsto Z (𝓝 0) (𝓝 1) := hZ0 ▸ hZ.tendsto
  filter_upwards [h, htY.eventually hl, htZ.eventually hl] with t ht hy hz
  exact hy.symm.trans ((congrArg S ht).trans hz)

#print axioms paper_curve_half
#print axioms paper_curve_half_unique

end Wigner.SupplementPV
