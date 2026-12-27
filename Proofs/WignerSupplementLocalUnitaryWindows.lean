module
public import SupplementHalfCurveApplication
public import Mathlib.Topology.UrysohnsLemma

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter TopologicalSpace Metric MeasureTheory
open scoped Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every positive window contains a positive measurable part which, in suitable
left-translated coordinates, lies in the prescribed identity neighborhood.
No assumption about where the original window lies is necessary. -/
theorem localUnitary_window [SecondCountableTopology G] [MeasurableSpace G]
    [OpensMeasurableSpace G] {μ : Measure G} {S V : Set G}
    (hS : MeasurableSet S) (hS₀ : μ S ≠ 0) (ho : IsOpen V) (hV : 1 ∈ V) :
    ∃ (a : G) (W : Set G), W ⊆ S ∧ MeasurableSet W ∧ μ W ≠ 0 ∧ ∀ x ∈ W, a*x ∈ V := by
  let U := fun a : G => (fun x => a*x) ⁻¹' V
  have hU (a : G) : IsOpen (U a) := ho.preimage (continuous_const.mul continuous_id)
  obtain ⟨I,hI,hEq⟩ := isOpen_iUnion_countable U hU
  have h : ∃ a : G, μ (S ∩ U a) ≠ 0 := by
    by_contra! hn
    let : Countable I := hI.to_subtype
    have hsub : S ⊆ ⋃ a : I, S ∩ U a := by
      intro x hx
      have hmem : x ∈ ⋃ a ∈ I, U a := by
        rw [hEq]
        exact mem_iUnion.mpr ⟨x⁻¹,show x⁻¹ * x ∈ V by simpa using hV⟩
      obtain ⟨a,ha,ha'⟩ := mem_iUnion₂.mp hmem
      exact mem_iUnion.mpr ⟨⟨a,ha⟩,hx,ha'⟩
    exact hS₀ (measure_mono_null hsub (measure_iUnion_null fun a => hn a))
  obtain ⟨a,ha⟩ := h
  exact ⟨a,S ∩ U a,inter_subset_left,hS.inter (hU a).measurableSet,ha,fun _ hx => hx.2⟩

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A continuous map into an arbitrary identity neighborhood that fixes a
smaller neighborhood pointwise. A cutoff in the chart gives a global map
without extending the local representation law. -/
theorem localUnitary_clip [T2Space G] [LocallyCompactSpace G]
    (C : PaperLocalAnalyticGroupChartDot G E) {U : Set G} (hU : U ∈ 𝓝 (1:G)) :
    ∃ φ : G → G, Continuous φ ∧ (∀ x, φ x ∈ U) ∧ φ =ᶠ[𝓝 1] id := by
  have ht : (0:E) ∈ C.chart.target := C.chart_one ▸ C.chart.map_source C.one_mem
  have hs : C.chart.symm 0 = 1 := by rw [← C.chart_one,C.chart.left_inv C.one_mem]
  have h₀ : C.chart.symm ⁻¹' U ∈ 𝓝 (0:E) :=
    (C.chart.symm.continuousAt ht).preimage_mem_nhds (by rwa [hs])
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp (inter_mem (C.chart.open_target.mem_nhds ht) h₀)
  let V := C.chart.source ∩ C.chart ⁻¹' Metric.ball (0:E) R
  have ho : IsOpen V := C.chart.isOpen_inter_preimage Metric.isOpen_ball
  have h₁ : (1:G) ∈ V :=
    ⟨C.one_mem,show C.chart 1 ∈ Metric.ball 0 R by rw [C.chart_one]; exact mem_ball_self hR⟩
  obtain ⟨K,hK,hKi,hKV⟩ := exists_compact_subset ho h₁
  obtain ⟨χ,hχ,_,hsupp,hχb⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen hK ho hKV
  let F := fun x => χ x • C.chart x
  have hc : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact χ.continuous.continuousAt.smul (C.chart.continuousAt (hsupp hx).1)
    · apply (continuousAt_const (y := (0:E))).congr_of_eventuallyEq
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
      change χ y = 0 at hy
      simp [F,hy]
  have hF (x : G) : F x ∈ Metric.ball (0:E) R := by
    by_cases hx : x ∈ tsupport χ
    · have h : C.chart x ∈ Metric.ball 0 R := (hsupp hx).2
      rw [Metric.mem_ball,dist_zero_right] at h ⊢
      rw [show F x = χ x • C.chart x from rfl,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (hχb x).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχb x).2).trans_lt h
    · have hz : χ x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
      simpa [F,hz] using hR
  refine ⟨C.chart.symm ∘ F,C.chart.symm.continuousOn.comp_continuous hc
    (fun x => (hBall (hF x)).1),fun x => (hBall (hF x)).2,?_⟩
  filter_upwards [mem_interior_iff_mem_nhds.mp hKi] with x hx
  have he : χ x = 1 := hχ hx
  simp only [Function.comp_apply,F,he,one_smul,C.chart.left_inv (hKV hx).1,id_eq]

#print axioms localUnitary_window
#print axioms localUnitary_clip
end Wigner.SupplementPV
