module
public import OvalCharge

@[expose] public section

noncomputable section
namespace Wigner.Fock
open Set Real Filter Topology

theorem ovalExcess_eq_dist {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty)
    (hc : Convex ℝ K) (z : ℂ) (t : ℝ) :
    ovalExcess K z t = Metric.infDist (lineProjection t z) (lineProjection t '' K) := by
  have ht : Continuous (lineProjection t) := by unfold lineProjection; fun_prop
  have hp : lineProjection (t+π) = (fun x : ℝ => -x) ∘ lineProjection t := by
    funext w
    simp [lineProjection,Real.cos_add_pi,Real.sin_add_pi]
    ring
  unfold ovalExcess ovalGap
  rw [hp, image_comp, image_neg_eq_neg, Real.sSup_neg, Function.comp_apply, neg_sub_neg]
  let s := lineProjection t '' K
  let x := lineProjection t z
  have h := hK.image ht
  have hn := hne.image (lineProjection t)
  have hl := h.sInf_mem hn
  have hr := h.sSup_mem hn
  apply le_antisymm
  · apply (Metric.le_infDist hn).mpr
    intro y hy
    rw [Real.dist_eq]
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact (sub_le_sub_left (le_csSup h.bddAbove hy) x).trans (le_abs_self _)
    · exact (sub_le_sub_right (csInf_le h.bddBelow hy) x).trans
        (by rw [← neg_sub x y]; exact neg_le_abs _)
  · by_cases h1 : x ≤ sSup s
    · by_cases h2 : sInf s ≤ x
      · have hx := (hc.isPreconnected.image _ ht.continuousOn).Icc_subset hl hr
          (show x ∈ Icc (sInf s) (sSup s) from ⟨h2,h1⟩)
        exact (Metric.infDist_le_dist_of_mem (x := x) hx).trans (by
          rw [dist_self]; exact le_max_left _ _)
      · apply (Metric.infDist_le_dist_of_mem hl).trans
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (lt_of_not_ge h2)),neg_sub]
        exact le_max_of_le_right (le_max_right _ _)
    · apply (Metric.infDist_le_dist_of_mem hr).trans
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr (lt_of_not_ge h1))]
      exact le_max_of_le_right (le_max_left _ _)

theorem exists_oval_trim_scale {ρ : ℝ} (hρ : 0 < ρ) (A B : ℝ) :
    ∃ η : ℝ, 0 < η ∧ η < ρ/4 ∧ 4 * ovalBudget ρ η A B ≤ π/2 := by
  have h : Continuous (fun η => 4 * ovalBudget ρ η A B) := by
    unfold ovalBudget
    fun_prop
  have h0 : 4 * ovalBudget ρ 0 A B < π/2 := by
    simp [ovalBudget, Real.pi_pos]
  have he : ∀ᶠ η : ℝ in 𝓝[>] 0, 4 * ovalBudget ρ η A B < π/2 :=
    (h.continuousWithinAt (s := Ioi 0) (x := 0)).eventually (gt_mem_nhds h0)
  have hs : ∀ᶠ η : ℝ in 𝓝[>] 0, η < ρ/4 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hη',hη''⟩ := (hp.and (hs.and he)).exists
  exact ⟨η,hη,hη',hη''.le⟩

#print axioms ovalExcess_eq_dist
#print axioms exists_oval_trim_scale
end Wigner.Fock
