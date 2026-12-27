module
public import OpposingRetainedResidual

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped ContDiff

/-- After the two unequal-energy rows, the remaining Cartesian
operator has exactly the exterior-plus-middle energy multiplier.
The bound absorbs the small-time, tail and two unequal contributions.
The scale dependence in both frequency and energy is explicit. -/
theorem retained_quadrant_assembled {e : ℝ} (he : 0 < e) :
    ∃ n : ℕ, ∀ l L E₀ C₀ ρ : ℝ,
      0 < l → l ≤ 1/2 → 64*Real.sqrt (shearB e) ≤ L*l → 0 < E₀ →
      0 ≤ ρ → ρ ≤ 1/4 → ρ ≤ separatedSlopeLowerDot l/2 →
    ∃ d : ℝ, 0 < d ∧
      ∀ (j : ℕ) (ε E₁ C₁ : ℝ), j ≤ 2 → 0 < ε → E₀ < E₁ → C₁ < C₀ →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-d) d →
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R, ∀ N K : ℕ, RetainedScales n R N K →
      ∃! T : PhysOp 4, RetainedSelectionRealization e L R l j χ n N K
          (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε) T ∧
        ‖(∫ p in retainedQuadrant, retainedAction e R hR j χ p) -
          (retainedIntegral (retainedAction e R hR j χ) (retainedLow R l) +
            retainedIntegral (retainedAction e R hR j χ) (retainedNear e L R l N) + T)‖ ≤ C := by
  obtain ⟨n,hGeo⟩ := retained_unequal_selection he
  refine ⟨n,?_⟩
  intro l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  obtain ⟨d₀,hd₀,hRows⟩ := hGeo l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  have hb0 : 0 < shearB e := by unfold shearB; positivity
  have hL0 : 0 < L := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hL) hl.le
  have hL' : 4*Real.sqrt (shearB e) ≤ L :=
    by linarith only [hL,mul_le_mul_of_nonneg_left hl' hL0.le,hL0]
  let d := min d₀ (1/(16*shearB e))
  have hδ : d ≤ 1/(16*shearB e) := min_le_right _ _
  have hsub : Icc (-d) d ⊆ Icc (-d₀) d₀ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨d,by unfold d; positivity,?_⟩
  intro j ε E₁ C₁ hj hε hE' hC χ hχ hχs hb
  have hχc : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hχs
  obtain ⟨C₁',hc₁,hT₁⟩ := hRows j true ε E₁ C₁ hj hε hE' hC χ hχ (hχs.trans hsub)
  obtain ⟨C₂',hc₂,hT₂⟩ := hRows j false ε E₁ C₁ hj hε hE' hC χ hχ (hχs.trans hsub)
  refine ⟨retainedAllowance e l + C₁' + C₂',
    add_nonneg (add_nonneg (retained_allowance_nonneg e hl) hc₁) hc₂,?_⟩
  intro R hR N K hs
  obtain ⟨S,hs₁,hS⟩ := hT₁ R hR N K hs
  obtain ⟨T,hs₂,hT⟩ := hT₂ R hR N K hs
  let A := retainedAction e R hR j χ
  let F := retainedIntegral A (retainedFar e L R l N K)
  let B := retainedIntegral A (retainedLow R l) + retainedIntegral A (retainedNear e L R l N)
  let J := ∫ p in retainedQuadrant, A p
  have hi : Integrable A volume := weightedPhysicalTube_integrable_four (R:=R) χ he
    (inv_pos.mpr (zero_lt_one.trans_le hR)) (inv_le_one_of_one_le₀ hR) hδ hj hχ.continuous hb
    (cutoff_zero_beyond_support hχs)
  have ht := retained_selection_residual he hR hl hl' hs hχ.continuous hχc hi hS hT
  refine ⟨F-S-T,⟨ht,?_⟩,fun _ h => retained_selection_unique h.1 ht⟩
  have hA : ‖J-(B+F)‖ ≤ retainedAllowance e l :=
    retained_remainder_bound he hL' hR hl hl' hs hδ hj hχ.continuous hb (cutoff_zero_beyond_support hχs)
  change ‖J-(B+(F-S-T))‖ ≤ _
  rw [show J-(B+(F-S-T)) = J-(B+F)+S+T by abel]
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hA hs₁)) hs₂)

#print axioms retained_quadrant_assembled
end Wigner.Opposing.Tube
