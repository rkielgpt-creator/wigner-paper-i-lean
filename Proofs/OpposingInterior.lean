module
public import OpposingShortTime
public import WignerTubeTailUniformAstra

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Set Wigner.Opposing.Tube Flandrin.InverseCutoff
open scoped Real ContDiff

/-- Positive frequencies left after removing the short initial strip,
the high-frequency tail and large values of the detuning product. -/
def criticalRegion (ε R a c : ℝ) : Set (ℝ × ℝ) :=
  (Ioi (2*R⁻¹) ×ˢ Ioi (0:ℝ)) \ {p | Tail.discarded ε (a*√R) c p}

theorem criticalRegion_mem (ε R a c : ℝ) (p : ℝ × ℝ) :
    p ∈ criticalRegion ε R a c ↔ 2*R⁻¹ < p.1 ∧ 0 < p.2 ∧
      |p.1| < a*√R ∧ |p.1| * |gamma (shearB ε) p.1 p.2| < c := by
  simp only [criticalRegion,mem_sdiff,mem_prod,mem_Ioi,mem_ofPred_eq,Tail.discarded,
    not_or,not_le,and_assoc]

theorem long_times_from_critical {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in criticalRegion ε R a c, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in Ioi (2*R⁻¹) ×ˢ Ioi (0:ℝ), tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C := by
  intro j hj
  obtain ⟨δ₀,hδ₀,hbound⟩ := hTube j hj
  let δ := min δ₀ (1/(16*shearB ε))
  have hβ := shearB_one_le ε
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hwidth : δ ≤ 1/(16*shearB ε) := min_le_right _ _
  have hsub : Icc (-δ) δ ⊆ Icc (-δ₀) δ₀ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨δ,hδ,?_⟩
  intro χ hχ hs hb
  obtain ⟨a,c,C,ha,hc,hC,hB⟩ := hbound χ hχ (hs.trans hsub) hb
  refine ⟨C + Tail.allowance ε 1 a c, add_nonneg hC (Tail.allowance_nonneg ε zero_le_one hc),?_⟩
  intro R hR
  have hσ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hi := weightedPhysicalTube_integrable_four (R:=R) χ hε hσ (inv_le_one_of_one_le₀ hR)
    hwidth hj hχ.continuous hb (cutoff_zero_beyond_support hs)
  let T := Ioi (2*R⁻¹) ×ˢ Ioi (0:ℝ)
  let D := {p | Tail.discarded ε (a*√R) c p}
  have hTD : MeasurableSet (T ∩ D) := (measurableSet_Ioi.prod measurableSet_Ioi).inter
    (Tail.discarded_measurable _ _ _)
  have hd : Disjoint (criticalRegion ε R a c) (T ∩ D) :=
    disjoint_left.mpr (fun _ hm hn => hm.2 hn.2)
  have hu : T = criticalRegion ε R a c ∪ (T ∩ D) := by
    change T = (T \ D) ∪ (T ∩ D)
    exact (sdiff_union_inter T D).symm
  unfold T at hu
  rw [hu,setIntegral_union hd hTD hi.integrableOn hi.integrableOn]
  exact (norm_add_le _ _).trans (add_le_add (hB R hR)
    (Tail.discarded_uniform χ hε hR hwidth hj hχ.continuous hb
      (cutoff_zero_beyond_support hs) ha hc hTD (fun _ h => h.2)))

#print axioms criticalRegion_mem
#print axioms long_times_from_critical
end Flandrin.OpposingGlobal
