module
public import OpposingRetainedPostCenter

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped ContDiff

/-- Only a bound for the sum of the physical low term and the
exterior-plus-middle operator is needed. For fixed n and j the
geometric parameters and the support radius can be selected before
the cutoff. At each R it suffices to bound one admissible finite
selection. The preceding theorem supplies its operator. -/
theorem quadrant_from_residual {ε : ℝ} (hε : 0 < ε)
    (hResidual : ∀ n j : ℕ, j ≤ 2 →
      ∃ l L E₀ E₁ C₁ C₀ ρ η δ₀ : ℝ,
        0 < l ∧ l ≤ 1/2 ∧ 64*Real.sqrt (shearB ε) ≤ L*l ∧
        0 < E₀ ∧ E₀ < E₁ ∧ C₁ < C₀ ∧ 0 ≤ ρ ∧ ρ ≤ 1/4 ∧
        ρ ≤ separatedSlopeLowerDot l/2 ∧ 0 < η ∧ 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ∃ N K : ℕ, RetainedScales n R N K ∧ ∀ T : PhysOp 4,
          RetainedSelectionRealization ε L R l j χ n N K
            (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ η) T →
          ‖retainedIntegral (retainedAction ε R hR j χ) (retainedLow R l) + T‖ ≤ C) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C := by
  obtain ⟨n,hGeo⟩ := retained_postcenter hε
  intro j hj
  obtain ⟨l,L,E₀,E₁,C₁,C₀,ρ,η,δ₀,hl,hl',hL,hE,hE',hC,hρ,hρ₁,hρ₂,hη,hδ₀,hLow⟩ :=
    hResidual n j hj
  obtain ⟨d,hd,hData⟩ := hGeo l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  refine ⟨min d δ₀,lt_min hd hδ₀,?_⟩
  intro χ hχ hs hb
  have hd' := hs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hδ' := hs.trans (Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
  obtain ⟨A,hA,hBound⟩ := hData j η E₁ C₁ hj hη hE' hC χ hχ hd' hb
  obtain ⟨B,hB,hRest⟩ := hLow χ hχ hδ' hb
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro R hR
  obtain ⟨N,K,hScales,hEstimate⟩ := hRest R hR
  obtain ⟨T,⟨ht,hErr⟩,_⟩ := hBound R hR N K hScales
  let G := ∫ p in retainedQuadrant, retainedAction ε R hR j χ p
  let F := retainedIntegral (retainedAction ε R hR j χ) (retainedLow R l) + T
  change ‖G‖ ≤ A+B
  exact (norm_le_norm_sub_add G F).trans (add_le_add hErr (hEstimate T ht))

#print axioms quadrant_from_residual
end Wigner.Opposing.Tube
