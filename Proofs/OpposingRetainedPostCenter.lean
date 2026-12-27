module
public import OpposingRetainedQuadrantAssembly
public import OpposingCenterNear

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped ContDiff

/-- For every admissible selection the remaining exterior-plus-middle
operator exists. After including the center bound only this operator
and the physical low term survive, up to a uniform error. -/
theorem retained_postcenter {e : ℝ} (he : 0 < e) :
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
          (retainedIntegral (retainedAction e R hR j χ) (retainedLow R l) + T)‖ ≤ C := by
  obtain ⟨n,hGeo⟩ := retained_quadrant_assembled he
  refine ⟨n,?_⟩
  intro l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  obtain ⟨d₀,hd₀,hData⟩ := hGeo l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  have hb0 : 0 < shearB e := by unfold shearB; positivity
  have hL0 : 0 < L := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) hL) hl.le
  obtain ⟨M,hM,hNear⟩ := retained_near_uniform he hL0
  let d := min d₀ (1/(16*shearB e))
  have hδ : d ≤ 1/(16*shearB e) := min_le_right _ _
  have hsub : Icc (-d) d ⊆ Icc (-d₀) d₀ :=
    Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
  refine ⟨d,by unfold d; positivity,?_⟩
  intro j ε E₁ C₁ hj hε hE' hC χ hχ hχs hb
  obtain ⟨C,hC0,hT⟩ := hData j ε E₁ C₁ hj hε hE' hC χ hχ (hχs.trans hsub) hb
  refine ⟨C+M,add_nonneg hC0 hM,?_⟩
  intro R hR N K hs
  obtain ⟨T,⟨ht,ht'⟩,_⟩ := hT R hR N K hs
  refine ⟨T,⟨ht,?_⟩,fun _ h => retained_selection_unique h.1 ht⟩
  let A := retainedAction e R hR j χ
  let J := ∫ p in retainedQuadrant, A p
  let B := retainedIntegral A (retainedLow R l)
  let D := retainedIntegral A (retainedNear e L R l N)
  have hd : ‖D‖ ≤ M := hNear hR hl hl' hδ hj hχ.continuous hb (cutoff_zero_beyond_support hχs)
  change ‖J-(B+T)‖ ≤ _
  rw [show J-(B+T) = J-(B+D+T)+D by abel]
  exact (norm_add_le _ _).trans (add_le_add ht' hd)

#print axioms retained_postcenter
end Wigner.Opposing.Tube
