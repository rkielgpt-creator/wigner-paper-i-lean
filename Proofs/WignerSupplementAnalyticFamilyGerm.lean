module
public import WignerSupplementAnalyticGroupGerm
public import WignerSupplementActualCompactAnalyticGroupWordEndpointCollarDot

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric Flandrin.Graph Wigner.Supplement51.Parametric
open scoped Topology

variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- An analytic group family through the identity near K × {0}.
Every condition is local, including the domain condition for the chart. -/
structure PaperAnalyticGroupFamilyGerm
    (C : PaperLocalAnalyticGroupChartDot G E) (K : Set X) (g : X → ℝ → G) : Prop where
  identity : ∀ u ∈ K, g u 0 = 1
  analytic : ∀ u ∈ K, AnalyticAt ℝ (fun p : X × ℝ => C.chart (g p.1 p.2)) (u,0)
  chartLocal : ∀ u ∈ K, ∀ᶠ p in 𝓝 (u,(0:ℝ)), g p.1 p.2 ∈ C.chart.source

/-- A single positive time radius gives continuity on every closed parameter
slice, using the inverse chart and compactness. -/
theorem paperAnalyticGroupFamilyGerm_collar
    (C : PaperLocalAnalyticGroupChartDot G E) (K : Set X) (hK : IsCompact K)
    (g : X → ℝ → G) (h : PaperAnalyticGroupFamilyGerm C K g) :
    ∃ R : ℝ, 0 < R ∧ ∀ u ∈ K, ContinuousOn (g u) (Icc (-R) R) := by
  obtain ⟨R,hR,hcont⟩ := oneParamCompactNormedTube_dot K hK
    (fun z : X × ℝ => ContinuousAt (Function.uncurry g) z)
    (fun u hu => paperAnalyticGroupGerm_eventually_continuousAt C (Function.uncurry g)
      (u,0) (h.analytic u hu) (h.chartLocal u hu))
  refine ⟨R,hR,?_⟩
  intro u hu t ht
  have hAt := hcont u hu t (by rw [Real.norm_eq_abs]; exact abs_le.mpr ht)
  have ht' : ContinuousAt (fun y : ℝ => (u,y)) t :=
    (continuous_const.prodMk continuous_id).continuousAt
  exact (hAt.comp (f := fun y : ℝ => (u,y)) (x := t) ht').continuousWithinAt

/-- Uniform clipping gives globally continuous representatives on K.
The agreement holds for every parameter, so it preserves the joint
analytic germ even at boundary points of K. -/
theorem paperAnalyticGroupFamilyGerm_extend
    (C : PaperLocalAnalyticGroupChartDot G E) (K : Set X) (hK : IsCompact K)
    (g : X → ℝ → G) (h : PaperAnalyticGroupFamilyGerm C K g) :
    ∃ (g' : X → ℝ → G) (R : ℝ), 0 < R ∧ PaperAnalyticGroupFamilyDot C K g' ∧
      ∀ u t, |t| ≤ R → g' u t = g u t := by
  obtain ⟨R,hR,hcont⟩ := paperAnalyticGroupFamilyGerm_collar C K hK g h
  let g' := fun u t => g u (localClipDot R t)
  have he (u : X) (t : ℝ) (ht : |t| ≤ R) : g' u t = g u t :=
    congrArg (g u) (localClip_eq_dot (abs_le.mp ht))
  have hev (u : X) : ∀ᶠ p : X × ℝ in 𝓝 (u,0), g' p.1 p.2 = g p.1 p.2 := by
    have hb : Prod.snd ⁻¹' Metric.closedBall (0:ℝ) R ∈ 𝓝 (u,(0:ℝ)) :=
      continuous_snd.continuousAt.preimage_mem_nhds (Metric.closedBall_mem_nhds _ hR)
    filter_upwards [hb] with p hp
    apply he
    change p.2 ∈ Metric.closedBall 0 R at hp
    simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using hp
  refine ⟨g',R,hR,⟨?_,?_,?_,?_⟩,he⟩
  · intro u hu
    exact (he u 0 (by simpa using hR.le)).trans (h.identity u hu)
  · intro u hu
    exact (hcont u hu).comp_continuous (localClip_continuous_dot R) (localClip_mem_dot hR.le)
  · intro u hu
    apply (h.analytic u hu).congr
    filter_upwards [hev u] with p hp
    exact congrArg C.chart hp.symm
  · intro u hu
    filter_upwards [hev u,h.chartLocal u hu] with p hp hp'
    exact hp.symm ▸ hp'

#check PaperAnalyticGroupFamilyGerm
#print axioms PaperAnalyticGroupFamilyGerm
#check paperAnalyticGroupFamilyGerm_collar
#print axioms paperAnalyticGroupFamilyGerm_collar
#check paperAnalyticGroupFamilyGerm_extend
#print axioms paperAnalyticGroupFamilyGerm_extend
end Wigner.SupplementPV
