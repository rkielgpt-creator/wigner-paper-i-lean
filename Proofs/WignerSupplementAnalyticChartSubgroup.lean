module

public import WignerSupplementAnalyticGroupGerm
public import Mathlib.Algebra.Group.Subgroup.Pointwise
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.OpenPartialHomeomorph.Constructions
public import Mathlib.Topology.Algebra.Group.Subgroup

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set TopologicalSpace Topology Filter
open scoped Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A countable dense subset of the identity chart generates a countable
subgroup. Its topological closure is open and is covered by countably many
translates of that chart. -/
theorem paper_chart_open_subgroup (C : PaperLocalAnalyticGroupChartDot G E) :
    ∃ S : Subgroup G, IsOpen (S : Set G) ∧ C.chart.source ⊆ S ∧ SecondCountableTopology S := by
  let : SecondCountableTopology C.chart.source :=
    C.chart.toHomeomorphSourceTarget.secondCountableTopology
  obtain ⟨D,hD,_,hDense⟩ := exists_countable_dense_subset C.chart.source
  let : Countable D := hD.to_subtype
  let K := Subgroup.closure D
  let letter : D ⊕ D → G := Sum.elim (fun x => x.1) (fun x => x.1⁻¹)
  let word (xs : List (D ⊕ D)) := (xs.map letter).prod
  have hw : (K : Set G) ⊆ Set.range word := by
    intro x hx
    induction hx using Subgroup.closure_induction_left with
    | one => exact ⟨[],rfl⟩
    | mul_left a ha b hb ih =>
        obtain ⟨xs,rfl⟩ := ih
        exact ⟨Sum.inl ⟨a,ha⟩ :: xs,rfl⟩
    | inv_mul_cancel a ha b hb ih =>
        obtain ⟨xs,rfl⟩ := ih
        exact ⟨Sum.inr ⟨a,ha⟩ :: xs,rfl⟩
  let : Countable K := ((Set.countable_range word).mono hw).to_subtype
  let S := K.topologicalClosure
  have hS : C.chart.source ⊆ (S : Set G) :=
    hDense.trans (closure_mono (show D ⊆ (K : Set G) from Subgroup.subset_closure))
  refine ⟨S,S.isOpen_of_mem_nhds (mem_of_superset (C.chart.open_source.mem_nhds C.one_mem) hS),hS,?_⟩
  let U (k : K) : Set S := {x | k.1⁻¹ * x.1 ∈ C.chart.source}
  let inst (k : K) : SecondCountableTopology (U k) := by
    let f : U k → C.chart.source := fun x => ⟨k.1⁻¹ * x.1.1,x.2⟩
    have hf : IsInducing f := by
      apply IsInducing.subtypeVal.of_comp_iff.mp
      exact (Homeomorph.mulLeft k.1⁻¹).isInducing.comp
        (IsInducing.subtypeVal.comp IsInducing.subtypeVal)
    exact hf.secondCountableTopology
  have hop (k : K) : IsOpen (U k) :=
    C.chart.open_source.preimage (continuous_const.mul continuous_subtypeVal)
  apply secondCountableTopology_of_countable_cover hop
  refine Set.eq_univ_of_forall fun x => ?_
  have hx : x.1 ∈ closure (K : Set G) := x.2
  obtain ⟨k,hk,hK⟩ := mem_closure_iff.mp hx ((fun k : G => k⁻¹ * x.1) ⁻¹' C.chart.source)
    (C.chart.open_source.preimage (continuous_inv.mul continuous_const))
    (by simpa only [Set.mem_preimage,inv_mul_cancel] using C.one_mem)
  exact Set.mem_iUnion.mpr ⟨⟨k,hK⟩,hk⟩

#check paper_chart_open_subgroup
#print axioms paper_chart_open_subgroup

/-- Pull back the identity chart to any open subgroup. Its multiplication
and inversion in coordinates coincide near zero with the original ones. -/
theorem paper_subgroup_chart (C : PaperLocalAnalyticGroupChartDot G E)
    (S : Subgroup G) (ho : IsOpen (S : Set G)) :
    ∃ B : PaperLocalAnalyticGroupChartDot S E,
      (∀ x : S, B.chart x = C.chart x) ∧ B.chart.source = Subtype.val ⁻¹' C.chart.source := by
  let V : Opens G := ⟨S,ho⟩
  have hV : Nonempty V := ⟨⟨1,S.one_mem⟩⟩
  let b : OpenPartialHomeomorph S E := C.chart.subtypeRestr hV
  have hs : b.source = Subtype.val ⁻¹' C.chart.source := C.chart.subtypeRestr_source hV
  have h₁ : (1:S) ∈ b.source := by rw [hs]; exact C.one_mem
  have h₀ : (0:E) ∈ b.target := by
    rw [← show b (1:S) = 0 from C.chart_one]
    exact b.map_source h₁
  have hEq : ∀ᶠ y in 𝓝 (0:E), ((b.symm y : S) : G) = C.chart.symm y := by
    filter_upwards [b.open_target.mem_nhds h₀] with y hy
    exact C.chart.subtypeRestr_symm_apply hV hy
  refine ⟨⟨b,h₁,C.chart_one,?_,?_⟩,fun _ => rfl,hs⟩
  · apply C.mul_analytic.congr
    filter_upwards [continuous_fst.continuousAt.eventually hEq,
      continuous_snd.continuousAt.eventually hEq] with p hp₁ hp₂
    change C.chart (C.chart.symm p.1 * C.chart.symm p.2) =
      C.chart (((b.symm p.1 : S) : G) * ((b.symm p.2 : S) : G))
    rw [hp₁,hp₂]
  · apply C.inv_analytic.congr
    filter_upwards [hEq] with y hy
    change C.chart ((C.chart.symm y)⁻¹) = C.chart (((b.symm y : S) : G)⁻¹)
    rw [hy]

#check paper_subgroup_chart
#print axioms paper_subgroup_chart

/-- Extend the inverse to the inclusion by the identity outside the
subgroup. All chart and integral arguments take place inside it. -/
def paperSubgroupPoint (S : Subgroup G) (x : G) : S := by
  classical
  exact if h : x ∈ S then ⟨x,h⟩ else 1

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem paperSubgroupPoint_coe (S : Subgroup G) {x : G} (hx : x ∈ S) :
    ((paperSubgroupPoint S x : S) : G) = x := by simp [paperSubgroupPoint,hx]

#check paperSubgroupPoint_coe
#print axioms paperSubgroupPoint_coe

/-- The identity, chart membership and analyticity of a curve germ survive
restriction to an open subgroup containing the identity chart. -/
theorem paper_curve_germ_subgroup (C : PaperLocalAnalyticGroupChartDot G E)
    (S : Subgroup G) (hs : C.chart.source ⊆ S)
    (B : PaperLocalAnalyticGroupChartDot S E)
    (hc : ∀ x : S, B.chart x = C.chart x)
    (hd : B.chart.source = Subtype.val ⁻¹' C.chart.source)
    (g : ℝ → G) (hg : PaperAnalyticGroupCurveGerm C g) :
    PaperAnalyticGroupCurveGerm B (fun t => paperSubgroupPoint S (g t)) := by
  refine ⟨Subtype.ext ?_,hg.analytic.congr ?_,?_⟩
  · rw [hg.identity,paperSubgroupPoint_coe S S.one_mem]; rfl
  · filter_upwards [hg.chartLocal] with t ht
    rw [hc,paperSubgroupPoint_coe S (hs ht)]
  · filter_upwards [hg.chartLocal] with t ht
    rw [hd,Set.mem_preimage,paperSubgroupPoint_coe S (hs ht)]
    exact ht

#check paper_curve_germ_subgroup
#print axioms paper_curve_germ_subgroup

end Wigner.SupplementPV
