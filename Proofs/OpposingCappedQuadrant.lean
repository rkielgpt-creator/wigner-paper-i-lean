module
public import OpposingCapSplit

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set MeasureTheory Flandrin.OpposingGlobal
open scoped ContDiff

/-- Only the detunings with 2^k ≤ R and η ≤ D are needed, for any
sufficiently small positive D. On high rows retain only qη ≤ H.
The fixed cap H is chosen before shrinking D or the tube support. -/
theorem quadrant_from_capped {ε : ℝ} (hε : 0 < ε)
    (hCap : ∀ n j : ℕ, j ≤ 2 →
      ∃ l L E₀ E₁ C₁ C₀ ρ η H D₀ δ₀ : ℝ,
        0 < l ∧ l ≤ 1/2 ∧ 64*Real.sqrt (shearB ε) ≤ L*l ∧
        0 < E₀ ∧ E₀ < E₁ ∧ C₁ < C₀ ∧ 0 ≤ ρ ∧ ρ ≤ 1/4 ∧
        ρ ≤ separatedSlopeLowerDot l/2 ∧ 0 < η ∧ 0 < H ∧ 0 < D₀ ∧ 0 < δ₀ ∧
      ∀ D : ℝ, 0 < D → D ≤ D₀ → D ≤ H/2 →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ∃ N K : ℕ, RetainedScales n R N K ∧ ∀ T : PhysOp 4,
          RetainedSubsetRealization ε L R l j χ n (liveDetunings R D K) (Finset.Ioc n N)
            (cappedBands (liveDetunings R D K) H)
            (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ η) T →
          ‖retainedIntegral (retainedAction ε R hR j χ) (retainedLow R l) + T‖ ≤ C) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C := by
  apply quadrant_from_residual hε
  obtain ⟨r,hr,hEx⟩ := retained_excess_residual hε
  intro n j hj
  obtain ⟨l,L,E₀,E₁,C₁,C₀,ρ,η,H,D₀,δ₀,hl,hl',hL,hE,hE',hC,hρ,hρ₁,hρ₂,hη,hH,hD₀,hδ₀,hGood⟩ :=
    hCap n j hj
  obtain ⟨d₁,hd₁,hBad⟩ := hEx n l L E₀ C₀ ρ hl hl' hL hE hρ hρ₁ hρ₂
  let D := min D₀ (min (H/2) (r*H/2))
  have hD : 0 < D := by unfold D; positivity
  have hdh : D ≤ H/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hdr : D ≤ r*H/2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨d₂,hd₂,hSplit⟩ := retained_capped_realization hl hl' hL hD
  let d := min δ₀ (min d₁ d₂)
  have hd : 0 < d := lt_min hδ₀ (lt_min hd₁ hd₂)
  refine ⟨l,L,E₀,E₁,C₁,C₀,ρ,η,d,hl,hl',hL,hE,hE',hC,hρ,hρ₁,hρ₂,hη,hd,?_⟩
  intro χ hχ hs hb
  have hs' (z : ℝ) (hz : d ≤ z) : tsupport χ ⊆ Icc (-z) z :=
    hs.trans (Icc_subset_Icc (neg_le_neg hz) hz)
  obtain ⟨A,hA,hG⟩ := hGood D hD (min_le_left _ _) hdh χ hχ (hs' δ₀ (min_le_left _ _)) hb
  obtain ⟨C,hC0,hB⟩ := hBad j η E₁ C₁ H hj hη hE' hC hH χ hχ
    (hs' d₁ ((min_le_right _ _).trans (min_le_left _ _))) hb
  refine ⟨A+C,add_nonneg hA hC0,?_⟩
  intro R hR
  obtain ⟨N,K,hsc,hbound⟩ := hG R hR
  refine ⟨N,K,hsc,?_⟩
  intro T ht
  let s := liveDetunings R D K
  let t := Finset.Ioc n N
  let w := excessBands s H
  let u := rowsWithExcess s t H
  have hw : ∀ m ∈ u, (w m).Nonempty ∧ w m ⊆ Finset.range K := by
    intro m hm
    exact ⟨(Finset.mem_filter.mp hm).2,fun k hk =>
      (live_detunings_iff.mp (Finset.mem_filter.mp hk).1).1⟩
  have hex : ∀ m ∈ u, ∀ k ∈ w m,
      unequalEta k ≤ H/2 ∧ unequalEta k ≤ r*H/2 ∧ H < unequalQ m * unequalEta k := by
    intro m _ k hk
    obtain ⟨hk',hn⟩ := Finset.mem_filter.mp hk
    have hkD := (live_detunings_iff.mp hk').2.2
    exact ⟨hkD.trans hdh,hkD.trans hdr,lt_of_not_ge hn⟩
  obtain ⟨B,hBn,hB'⟩ := hB R hR N K hsc u w (Finset.filter_subset _ _) hw hex
  have hsmall := hSplit χ (hs' d₂ ((min_le_right _ _).trans (min_le_right _ _)))
    R hR n j N K H _ T B ht hB'
  have hfin := (norm_add_le _ B).trans (add_le_add (hbound (T-B) hsmall) hBn)
  rw [add_assoc,sub_add_cancel] at hfin
  exact hfin

#print axioms quadrant_from_capped
end Wigner.Opposing.Tube
