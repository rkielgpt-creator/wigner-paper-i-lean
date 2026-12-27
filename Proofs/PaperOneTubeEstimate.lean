module
public import PaperOneOpposingUpper

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open Flandrin.OpposingTemporal.Stationary.Low Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingGlobal.Swap Flandrin.OpposingTemporal Flandrin.OpposingShell
open Wigner.PaperOneTrapasso
open scoped Real ContDiff SchwartzMap

/-- Supplement Proposition 6.1 for an arbitrary real smooth cutoff,
given the two single-band estimates. In contrast with the intermediate
quadrant estimates, this integral runs over the entire frequency plane. -/
theorem tube_from_two_estimates {ε : ℝ} (he : 0 < ε)
    (hMid : RowMiddleCells ε) (hExt : Exterior.Pointwise ε) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C := by
  apply tube_bound_of_positive_quadrant he
  apply quadrant_from_capped he
  have hInputs := retained_rows_from_cells he hMid (Exterior.cells he hExt)
  obtain ⟨c₁,hc₁,hc₂,hLow⟩ := retained_relative_low he
  have hRelative : ∀ n j : ℕ, j ≤ 2 →
      ∃ l L c E₀ E₁ C₁ C₀ ρ η H D₀ δ₀ : ℝ,
        0 < l ∧ l ≤ 1/2 ∧ 64*Real.sqrt (shearB ε) ≤ L*l ∧ 1 ≤ L ∧
        0 < c ∧ c ≤ 1/24 ∧ 4*shearB ε*l ≤ c ∧
        0 < E₀ ∧ E₀ < E₁ ∧ C₁ < C₀ ∧ 0 ≤ ρ ∧ ρ ≤ 1/4 ∧
        ρ ≤ separatedSlopeLowerDot l/2 ∧ 0 < η ∧ 0 < H ∧ 0 < D₀ ∧ 0 < δ₀ ∧
      ∀ D : ℝ, 0 < D → D ≤ D₀ → D ≤ H/2 →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖block 4 ε (one_div_pos.mpr (zero_lt_one.trans_le hR)) R j χ
          (retainedRelativeLow ε R l L c)‖ ≤ A ∧
        ∃ N K : ℕ, RetainedScales n R N K ∧
          ∀ (ℓ : ℕ) (v f : 𝓢(ℝ,ℂ)), HasCompactSupport (v:ℝ → ℂ) →
          HasCompactSupport (f:ℝ → ℂ) → (∀ u, u ≤ 0 → v u = 0) → (∀ u, u ≤ 0 → f u = 0) →
          ‖radialSum ε L R l j ℓ χ n (liveDetunings R D K) (Finset.Ioc n N)
            (cappedBands (liveDetunings R D K) H)
            (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ η) v f‖ ≤
            B * (‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖) := by
    intro n j hj
    obtain ⟨l,L,c,E₀,E₁,C₁,C₀,ρ,η,H,D₀,δ₀,hl,hl',hLl,hL,hc,hc',hsmall,
        hE,hE',hC,hρ,hρ₁,hρ₂,hη,hH,hD₀,hδ₀,hData⟩ := hInputs c₁ hc₁ hc₂ n j hj
    have hbe : 1 ≤ shearB ε := by unfold shearB; nlinarith [sq_nonneg ε]
    have hbe' := zero_lt_one.trans_le hbe
    let d' := min δ₀ (1/(16*shearB ε))
    refine ⟨l,L,c,E₀,E₁,C₁,C₀,ρ,η,H,D₀,d',hl,hl',hLl,by linarith only [hbe,hL],hc,
      hc'.trans hc₂,hsmall,hE,hE',hC,hρ,hρ₁,hρ₂,hη,hH,hD₀,lt_min hδ₀ (by positivity),?_⟩
    intro D hD hD' hDH χ hχ hs hb
    have hs' := hs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
    have hs'' := hs.trans (Icc_subset_Icc (neg_le_neg (min_le_right _ _)) (min_le_right _ _))
    have hχs : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hs
    obtain ⟨C,hCp,hRows⟩ := hData D hD hD' hDH χ hχ hs' hb
    obtain ⟨A,hA,hav⟩ := hLow j L c l χ hj hL hc hc' hl hsmall hχ hb hs''
    refine ⟨A,|radialConstant C C|,hA,abs_nonneg _,?_⟩
    intro R hR
    obtain ⟨N,K,hscl,hI⟩ := hRows R hR
    refine ⟨hav R hR,N,K,hscl,?_⟩
    intro ℓ v f hv hf hvp hfp
    obtain ⟨hri,hrh⟩ := hI ℓ v f hv hf hvp hfp
    exact radial_estimates_on_cap he hR hl hχ.continuous hχs hv hf hCp hri hrh
  intro n j hj
  obtain ⟨l,L,c,E₀,E₁,C₁,C₀,ρ,η,H,D₀,δ₀,hl,hl',hLl,hL,hc,hc',hsmall,
      hE,hE',hC,hρ,hρ₁,hρ₂,hη,hH,hD₀,hδ₀,hData⟩ := hRelative n j hj
  let d := min δ₀ (1/(16*shearB ε))
  have hbe : 0 < shearB ε := by unfold shearB; positivity
  have hd : d ≤ 1/(16*shearB ε) := min_le_right _ _
  refine ⟨l,L,E₀,E₁,C₁,C₀,ρ,η,H,D₀,d,hl,hl',hLl,hE,hE',hC,hρ,hρ₁,hρ₂,hη,hH,hD₀,
    lt_min hδ₀ (by positivity),?_⟩
  intro D hD hD' hDH χ hχ hs hb
  have hs' := hs.trans (Icc_subset_Icc (neg_le_neg (min_le_left _ _)) (min_le_left _ _))
  have hχs : HasCompactSupport χ := isCompact_Icc.of_isClosed_subset (isClosed_tsupport χ) hs
  obtain ⟨A,B,hA,hB,hEst⟩ := hData D hD hD' hDH χ hχ hs' hb
  obtain ⟨M,hM,hWide⟩ := Wigner.Opposing.Tube.Wide.retained_low_relative he hL hl hl'
    hc hc' hsmall hd hj hχ hb (cutoff_zero_beyond_support hs)
  refine ⟨M+A+B,by positivity,?_⟩
  intro R hR
  obtain ⟨hLow,N,K,hsc,hSum⟩ := hEst R hR
  refine ⟨N,K,hsc,?_⟩
  intro T ht
  have hT := residual_scalar_bound he (zero_lt_one.trans_le hR) hl hχ.continuous hχs hB ht hSum
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_le_norm_sub_add _ _).trans (add_le_add (hWide R hR) hLow)) hT)

#print axioms tube_from_two_estimates
end Flandrin.InverseCutoff
