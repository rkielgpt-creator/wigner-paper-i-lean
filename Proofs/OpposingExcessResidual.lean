module
public import OpposingRetainedSparse

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal
open scoped ContDiff

/-- On sparse high cells beyond the product cap, subtract the two
ratio terms on exactly the set used in the full physical mask. -/
theorem retained_excess_residual {e : ℝ} (he : 0 < e) :
    ∃ r : ℝ, 0 < r ∧ ∀ n : ℕ, ∀ l L E₀ C₀ ρ : ℝ,
      0 < l → l ≤ 1/2 → 64*Real.sqrt (shearB e) ≤ L*l → 0 < E₀ →
      0 ≤ ρ → ρ ≤ 1/4 → ρ ≤ separatedSlopeLowerDot l/2 →
    ∃ d : ℝ, 0 < d ∧
      ∀ (j : ℕ) (ε E₁ C₁ H : ℝ), j ≤ 2 → 0 < ε → E₀ < E₁ → C₁ < C₀ → 0 < H →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-d) d →
        (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R → ∀ N K : ℕ, RetainedScales n R N K →
      ∀ (t : Finset ℕ) (w : ℕ → Finset ℕ), t ⊆ Finset.Ioc n N →
      (∀ m ∈ t, (w m).Nonempty ∧ w m ⊆ Finset.range K) →
      (∀ m ∈ t, ∀ k ∈ w m, unequalEta k ≤ H/2 ∧ unequalEta k ≤ r*H/2 ∧
        H < unequalQ m * unequalEta k) →
      ∃ T : PhysOp 4, ‖T‖ ≤ C ∧ RetainedSubsetRealization e L R l j χ n ∅ t w
        (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ ε) T := by
  obtain ⟨r,hr,hGeo⟩ := retained_unequal_subset he
  refine ⟨r,hr,?_⟩
  intro n l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  obtain ⟨d₀,hd₀,hData⟩ := hGeo n l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  let d := min d₀ (1/(16*shearB e))
  have hd : d ≤ 1/(16*shearB e) := min_le_right _ _
  have hb' : 0 < shearB e := by unfold shearB; positivity
  refine ⟨d,lt_min hd₀ (by positivity),?_⟩
  intro j ε E₁ C₁ H hj hε hE' hC hH χ hχ hs hb
  have hs' := hs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hχc : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hs
  have hz := cutoff_zero_beyond_support hs
  obtain ⟨B,hB,hS⟩ := hData j true ε E₁ C₁ hj hε hE' hC χ hχ hs'
  obtain ⟨D,hD,hT⟩ := hData j false ε E₁ C₁ hj hε hE' hC χ hχ hs'
  refine ⟨|retainedAllowance e (H/4)|+B+D,by positivity,?_⟩
  intro R hR N K hscl t w ht hw hex
  have hrow : ∀ m ∈ t, (unequalQ m)^2 ≤ R ∧ 1/unequalQ m ≤ r := by
    intro m hm
    obtain ⟨k,hk⟩ := (hw m hm).1
    obtain ⟨hm',hr',h⟩ := hex m hm k hk
    exact ⟨hscl.frequency m (ht hm),
      (residual_bad_scale (zero_lt_one.trans_le (unequalQ_one_le m)) hH hm' hr' h).2⟩
  obtain ⟨S,hSn,hsS⟩ := hS R hR ∅ t w hrow
  obtain ⟨T,hTn,hsT⟩ := hT R hR ∅ t w hrow
  let A := retainedIntegral (retainedAction e R hR j χ) (retainedHighMask e L R t w)
  have hA : ‖A‖ ≤ retainedAllowance e (H/4) :=
    retained_excess_uniform he hR hl hl' hH hd hj hχ.continuous hb hz hscl.lower ht
      (fun m hm => (hw m hm).2) (fun m hm k hk => (hex m hm k hk).2.2)
  have hi : Integrable (retainedAction e R hR j χ) volume :=
    weightedPhysicalTube_integrable_four (R:=R) χ he (inv_pos.mpr (zero_lt_one.trans_le hR))
      (inv_le_one_of_one_le₀ hR) hd hj hχ.continuous hb hz
  refine ⟨A-S-T,?_,retained_subset_residual he hR hl hχ.continuous hχc
    (retained_high_realization hi l n t w) hsS hsT⟩
  exact (norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hA.trans (le_abs_self _)) hSn)) hTn)

#print axioms retained_excess_residual
end Wigner.Opposing.Tube
