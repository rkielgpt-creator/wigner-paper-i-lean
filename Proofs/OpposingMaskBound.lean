module
public import OpposingMask

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Set Wigner.Opposing.Tube Flandrin.InverseCutoff
open scoped Real ContDiff

/-- A measurable partition equal to one in the critical region may have
smooth edges on all three sides. The difference has uniformly bounded norm. -/
theorem mask_remainder_uniform {ε R δ a c : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (hε : 0 < ε) (hR : 1 ≤ R) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hχc : Continuous χ) (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχsupp : ∀ u, δ < |u| → χ u=0)
    (ha : 0 < a) (hc : 0 < c)
    (m : ℝ × ℝ → ℂ) (hm : Measurable m) (hb : ∀ p, ‖m p‖ ≤ 1)
    (hz : ∀ p ∈ criticalRegion ε R a c, m p = 0) :
    ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2},
       m p • tubeWeightedAction (globalShearFamily 4 ε (inv_pos.mpr (zero_lt_one.trans_le hR)))
          ε R⁻¹ R j χ p‖ ≤
      2 * fixedTubeWeightConstant ε 1 1 * (3 + 2 * shearB ε)^2 * π +
        Tail.allowance ε 1 a c := by
  have hR0 := zero_lt_one.trans_le hR
  have hσ := inv_pos.mpr hR0
  let F := tubeWeightedAction (globalShearFamily 4 ε hσ) ε R⁻¹ R j χ
  have hi : Integrable F volume := weightedPhysicalTube_integrable_four (R:=R) χ hε hσ
    (inv_le_one_of_one_le₀ hR) hδ hj hχc hχ hχsupp
  have him : Integrable (fun p => m p • F p) volume := by
    refine hi.norm.mono' (hm.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun p => by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hb p))
  let S := Ioc (0:ℝ) (2*R⁻¹) ×ˢ Ioi (0:ℝ)
  let T := Ioi (2*R⁻¹) ×ˢ Ioi (0:ℝ)
  have hT : MeasurableSet T := measurableSet_Ioi.prod measurableSet_Ioi
  have hd : Disjoint S T := by
    exact disjoint_left.mpr (fun _ h₁ h₂ => (not_lt.mpr h₁.1.2) h₂.1)
  have hu : {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2} = S ∪ T := by
    ext p
    simp only [S,T,mem_ofPred_eq,mem_union,mem_prod,mem_Ioc,mem_Ioi]
    have : 0 < 2*R⁻¹ := by positivity
    grind
  rw [hu,setIntegral_union hd hT him.integrableOn him.integrableOn]
  refine (norm_add_le _ _).trans (add_le_add
    (short_mask_uniform χ m hb hm hε hR hδ hj hχc hχ hχsupp) ?_)
  have hp (u : ℝ) : |χ u| ≤ 1 := by rw [abs_of_nonneg (hχ u).1]; exact (hχ u).2
  have hq (p : ℝ × ℝ) : ‖T.indicator m p‖ ≤ 1 := by
    by_cases h : p ∈ T
    · rw [indicator_of_mem h]; exact hb p
    · rw [indicator_of_notMem h,norm_zero]; exact zero_le_one
  have hs (p : ℝ × ℝ) (hmn : T.indicator m p ≠ 0) : Tail.discarded ε (a*√R) c p := by
    have ht : p ∈ T := by_contra fun h => hmn (indicator_of_notMem h m)
    by_contra hw
    exact hmn ((indicator_of_mem ht m).trans (hz p ⟨ht,hw⟩))
  have htail := (Tail.uniform_discarded_tube hε hσ hR (inv_mul_cancel₀ hR0.ne')
    hδ hj hχc hp hχsupp ha hc (hm.indicator hT) hq hs).2.2
  have he : (fun p => T.indicator m p • F p) = T.indicator (fun p => m p • F p) := by
    ext1 p
    by_cases h : p ∈ T <;> simp [h]
    exact zero_smul ℂ (F p)
  change ‖∫ p, T.indicator m p • F p‖ ≤ 1 * Tail.allowance ε 1 a c at htail
  rw [he,integral_indicator hT,one_mul] at htail
  exact htail

#print axioms mask_remainder_uniform
end Flandrin.OpposingGlobal
