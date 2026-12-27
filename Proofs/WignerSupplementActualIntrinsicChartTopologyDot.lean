module

public import WignerSupplementGeneralAnalyticGroupInterfaceDot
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

/-- A genuine open local chart at the identity separates the identity
from every other group point. The existing topological group
separation theorem then supplies Hausdorffness globally. -/
theorem paperLocalAnalyticGroupChart_t2Space_dot
    (C : PaperLocalAnalyticGroupChartDot G E) : T2Space G := by
  apply IsTopologicalGroup.t2Space_of_one_sep
  intro x hx
  by_cases hxs : x ∈ C.chart.source
  · have hne : C.chart 1 ≠ C.chart x := by
      intro he
      exact hx (C.chart.injOn hxs C.one_mem he.symm)
    refine ⟨C.chart.source ∩ C.chart ⁻¹' ({C.chart x} : Set E)ᶜ, ?_, ?_⟩
    · apply (C.chart.isOpen_inter_preimage isOpen_compl_singleton).mem_nhds
      exact ⟨C.one_mem, hne⟩
    · intro h
      exact h.2 (Set.mem_singleton _)
  · exact ⟨C.chart.source, C.chart.open_source.mem_nhds C.one_mem,hxs⟩

/-- A compact coordinate neighborhood inside the target pulls back
to a genuine compact neighborhood of the group identity. The
topological group translations give local compactness everywhere.
Finite dimensionality is used only for the coordinate space. -/
theorem paperLocalAnalyticGroupChart_locallyCompactSpace_dot
    (C : PaperLocalAnalyticGroupChartDot G E) : LocallyCompactSpace G := by
  let : T2Space G := paperLocalAnalyticGroupChart_t2Space_dot C
  have ht : C.chart.target ∈ 𝓝 (C.chart 1) :=
    C.chart.open_target.mem_nhds (C.chart.map_source C.one_mem)
  obtain ⟨K,hKn,hKt,hKc⟩ := local_compact_nhds ht
  have hc : ContinuousAt C.chart (1:G) :=
    C.chart.continuousOn.continuousAt (C.chart.open_source.mem_nhds C.one_mem)
  have hpre : C.chart ⁻¹' K ∈ 𝓝 (1:G) := hc.preimage_mem_nhds hKn
  have hI : C.chart.source ∩ C.chart ⁻¹' K ∈ 𝓝 (1:G) :=
    inter_mem (C.chart.open_source.mem_nhds C.one_mem) hpre
  have hn : C.chart.symm '' K ∈ 𝓝 (1:G) :=
    mem_of_superset hI (fun x hx => ⟨C.chart x,hx.2,C.chart.left_inv hx.1⟩)
  have hk : IsCompact (C.chart.symm '' K) :=
    hKc.image_of_continuousOn (C.chart.symm.continuousOn.mono hKt)
  exact hk.locallyCompactSpace_of_mem_nhds_of_group hn

#print axioms paperLocalAnalyticGroupChart_t2Space_dot
#print axioms paperLocalAnalyticGroupChart_locallyCompactSpace_dot
end Wigner.Supplement51.Parametric
