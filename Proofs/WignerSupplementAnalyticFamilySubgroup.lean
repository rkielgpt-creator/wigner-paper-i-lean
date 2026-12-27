module
public import WignerSupplementAnalyticFamilyGerm
public import WignerSupplementAnalyticChartSubgroup

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Flandrin.Graph Wigner.Supplement51.Parametric
open scoped Topology

variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Restrict the compact family to the open subgroup containing the identity
chart. The uniform time radius works for every parameter in K. -/
theorem paper_family_germ_subgroup (C : PaperLocalAnalyticGroupChartDot G E)
    (S : Subgroup G) (hs : C.chart.source ⊆ S)
    (B : PaperLocalAnalyticGroupChartDot S E)
    (hc : ∀ x : S, B.chart x = C.chart x)
    (hd : B.chart.source = Subtype.val ⁻¹' C.chart.source)
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G)
    (hg : PaperAnalyticGroupFamilyGerm C K g) :
    ∃ f : X → ℝ → S, PaperAnalyticGroupFamilyGerm B K f ∧
      ∃ R : ℝ, 0 < R ∧ ∀ u ∈ K, ∀ t, |t| ≤ R → (f u t : G) = g u t := by
  refine ⟨fun u t => paperSubgroupPoint S (g u t),⟨?_,?_,?_⟩,?_⟩
  · intro u hu
    apply Subtype.ext
    rw [hg.identity u hu,paperSubgroupPoint_coe S S.one_mem]
    rfl
  · intro u hu
    apply (hg.analytic u hu).congr
    filter_upwards [hg.chartLocal u hu] with p hp
    rw [hc,paperSubgroupPoint_coe S (hs hp)]
  · intro u hu
    filter_upwards [hg.chartLocal u hu] with p hp
    rw [hd,Set.mem_preimage,paperSubgroupPoint_coe S (hs hp)]
    exact hp
  obtain ⟨R,hR,htube⟩ := oneParamCompactNormedTube_dot K hK
    (fun z : X × ℝ => g z.1 z.2 ∈ C.chart.source) hg.chartLocal
  refine ⟨R,hR,?_⟩
  intro u hu t ht
  exact paperSubgroupPoint_coe S (hs (htube u hu t (by rwa [Real.norm_eq_abs])))

#check paper_family_germ_subgroup
#print axioms paper_family_germ_subgroup
end Wigner.SupplementPV
