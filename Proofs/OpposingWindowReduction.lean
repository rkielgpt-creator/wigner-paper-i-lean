module
public import OpposingSmoothMask

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Set Wigner.Opposing.Tube Flandrin.InverseCutoff
open scoped Real ContDiff

theorem quadrant_from_smooth {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2},
            (smoothWindow ε R a c p : ℂ) • tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, tubeWeightedAction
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
  have hw := fixedTubeWeightConstant_nonneg ε 1 1
  have hn := Tail.allowance_nonneg (a:=a) ε zero_le_one hc
  refine ⟨C + (2 * fixedTubeWeightConstant ε 1 1 * (3+2*shearB ε)^2 * π +
    Tail.allowance ε 1 a c), by positivity, ?_⟩
  intro R hR
  have hr := zero_lt_one.trans_le hR
  let F := tubeWeightedAction (globalShearFamily 4 ε (inv_pos.mpr hr)) ε R⁻¹ R j χ
  let m := fun p => (smoothWindow ε R a c p : ℂ)
  let T := {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}
  have hi : Integrable F volume := weightedPhysicalTube_integrable_four (R:=R) χ hε
    (inv_pos.mpr hr) (inv_le_one_of_one_le₀ hR) hwidth hj hχ.continuous hb
    (cutoff_zero_beyond_support hs)
  have hm : Measurable m :=
    (Complex.continuous_ofReal.comp (smoothWindow_contDiff ε R a c).continuous).measurable
  have hmb (p : ℝ × ℝ) : ‖m p‖ ≤ 1 := by
    obtain ⟨hl,hu⟩ := smoothWindow_range ε R a c p
    unfold m
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl]
    exact hu
  have hrb (p : ℝ × ℝ) : ‖(1 : ℂ)-m p‖ ≤ 1 := by
    obtain ⟨hl,hu⟩ := smoothWindow_range ε R a c p
    unfold m
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_self _ hl
  have hz (p : ℝ × ℝ) (hp : p ∈ criticalRegion ε R a c) : (1:ℂ)-m p = 0 := by
    simp only [m,smoothWindow_plateau hr ha hc hp,Complex.ofReal_one,sub_self]
  have him : Integrable (fun p => m p • F p) volume := by
    refine hi.norm.mono' (hm.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun p => by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hmb p))
  have he : (∫ p in T, F p) = (∫ p in T, m p • F p) + (∫ p in T, (1 - m p) • F p) := by
    have hs' (p : ℝ × ℝ) : ((1 : ℂ) - m p) • F p = F p - m p • F p := by
      exact (sub_smul (1:ℂ) (m p) (F p)).trans (congrArg (fun v => v - m p • F p) (one_smul ℂ (F p)))
    simp_rw [hs']
    rw [integral_sub hi.integrableOn him.integrableOn,add_sub_cancel]
  change ‖∫ p in T, F p‖ ≤ _
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hB R hR)
    (mask_remainder_uniform χ hε hR hwidth hj hχ.continuous hb (cutoff_zero_beyond_support hs)
      ha hc (fun p => 1-m p) (measurable_const.sub hm) hrb hz))

#print axioms quadrant_from_smooth
end Flandrin.OpposingGlobal
