module
public import OpposingTubeReflections

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal

open MeasureTheory Set Filter Wigner.Opposing.Tube
open scoped ContDiff

/-- Each frequency reflection preserves the norm of the operator integral.
The two coordinate axes have zero area. -/
theorem tube_norm_le_positive_quadrant {d : ℕ} {ε σ : ℝ} (hσ : 0 < σ)
    (R : ℝ) (j : ℕ) (χ : ℝ → ℝ)
    (hi : Integrable (tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ)
      (volume : Measure (ℝ × ℝ))) :
    ‖∫ p : ℝ × ℝ, tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ p‖ ≤
      4 * ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2},
        tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ p‖ := by
  let T := tubeWeightedAction (globalShearFamily d ε hσ) ε σ R j χ
  let A := {p : ℝ × ℝ | 0 < p.1}
  let B := {p : ℝ × ℝ | 0 < p.2}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_fst
  have hB : MeasurableSet B := measurableSet_lt measurable_const measurable_snd
  have h0 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by simp [ae_iff]
  have hx : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h0
  have hy : ∀ᵐ p : ℝ × ℝ ∂volume, p.2 ≠ 0 := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_snd.ae h0
  have hneg : (∫ p in Aᶜ, T p) = tubeAdjoint d (∫ p in A, T p) := by
    have hset : (Neg.neg ⁻¹' Aᶜ) =ᵐ[volume] A := by
      filter_upwards [hx] with p hp
      change (¬ 0 < -p.1) ↔ 0 < p.1
      constructor <;> intro h <;> grind
    have hm : MeasurePreserving (Neg.neg : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod]
      exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
    rw [← hm.setIntegral_preimage_emb
      (MeasurableEquiv.neg (ℝ × ℝ)).measurableEmbedding T Aᶜ, setIntegral_congr_set hset,
      ← LinearIsometry.integral_comp_comm]
    exact integral_congr_ae (Eventually.of_forall (tubeAction_adjoint hσ R j χ))
  let e := (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.neg ℝ)
  have he : MeasurePreserving e volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id (volume : Measure ℝ)).prod (Measure.measurePreserving_neg volume)
  have href : (∫ p in Bᶜ ∩ A, T p) = tubeTranspose d (∫ p in B ∩ A, T p) := by
    have hset : e ⁻¹' (Bᶜ ∩ A) =ᵐ[volume] B ∩ A := by
      filter_upwards [hy] with p hp
      change ((¬ 0 < -p.2) ∧ 0 < p.1) ↔ (0 < p.2 ∧ 0 < p.1)
      apply and_congr_left
      intro _
      constructor <;> intro h <;> grind
    rw [← he.setIntegral_preimage_emb e.measurableEmbedding T (Bᶜ ∩ A),
      setIntegral_congr_set hset, ← LinearIsometry.integral_comp_comm]
    exact integral_congr_ae (Eventually.of_forall (tubeAction_transpose hσ R j χ))
  have hsplit : (∫ p in B ∩ A, T p) + (∫ p in Bᶜ ∩ A, T p) = ∫ p in A, T p := by
    have h := integral_add_compl hB (show Integrable T (volume.restrict A) from hi.integrableOn)
    rw [Measure.restrict_restrict hB,Measure.restrict_restrict hB.compl] at h
    exact h
  change ‖∫ p, T p‖ ≤ 4 * ‖∫ p in A ∩ B, T p‖
  have hhalf : ‖∫ p in A, T p‖ ≤ 2 * ‖∫ p in A ∩ B, T p‖ := by
    rw [← hsplit,href,inter_comm B A]
    exact (norm_add_le _ _).trans_eq (by rw [LinearIsometry.norm_map,two_mul])
  rw [← integral_add_compl hA hi,hneg]
  refine (norm_add_le _ _).trans ?_
  rw [LinearIsometry.norm_map]
  linarith

/-- A bound on normalized cutoffs on the positive quadrant supplies the
original hTube, including all signed smooth cutoffs. -/
theorem tube_bound_of_positive_quadrant {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C := by
  apply tube_bound_of_normalized hε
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
  obtain ⟨C,hC,hB⟩ := hbound χ hχ (hs.trans hsub) hb
  refine ⟨4*C,by positivity,?_⟩
  intro R hR
  have hσ : 0 < R⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hR)
  have hi := weightedPhysicalTube_integrable_four (R:=R) χ hε hσ (inv_le_one_of_one_le₀ hR)
    hwidth hj hχ.continuous hb (cutoff_zero_beyond_support hs)
  exact (tube_norm_le_positive_quadrant hσ R j χ hi).trans
    (mul_le_mul_of_nonneg_left (hB R hR) (by norm_num))

#print axioms tube_norm_le_positive_quadrant
#print axioms tube_bound_of_positive_quadrant
end Flandrin.OpposingGlobal

