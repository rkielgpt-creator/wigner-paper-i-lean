module
public import PaperOneRelative
public import OpposingScalarCosts
public import OpposingJoinUniform

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open Flandrin.OpposingTemporal.Stationary.Low Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingGlobal.Swap Flandrin.OpposingTemporal Flandrin.OpposingShell
open Wigner.PaperOneTrapasso
open scoped Real ContDiff SchwartzMap

/-- For one fixed harmonic and one frequency, bound the middle
energy sum and each exterior term. These estimates are required only
in the intermediate and high ranges. -/
theorem upper_from_retained_rows {ε : ℝ} (he : 0 < ε)
    (hInputs : ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ 1/24 →
      ∀ n j : ℕ, j ≤ 2 →
      ∃ l L c E₀ E₁ C₁ C₀ ρ η H D₀ δ₀ : ℝ,
        0 < l ∧ l ≤ 1/2 ∧ 64*Real.sqrt (shearB ε) ≤ L*l ∧ 16*shearB ε ≤ L ∧
        0 < c ∧ c ≤ c₁ ∧ 4*shearB ε*l ≤ c ∧
        0 < E₀ ∧ E₀ < E₁ ∧ C₁ < C₀ ∧ 0 ≤ ρ ∧ ρ ≤ 1/4 ∧
        ρ ≤ separatedSlopeLowerDot l/2 ∧ 0 < η ∧ 0 < H ∧ 0 < D₀ ∧ 0 < δ₀ ∧
      ∀ D : ℝ, 0 < D → D ≤ D₀ → D ≤ H/2 →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
        ∃ N K : ℕ, RetainedScales n R N K ∧
          ∀ (ℓ : ℕ) (v f : 𝓢(ℝ,ℂ)), HasCompactSupport (v:ℝ → ℂ) →
          HasCompactSupport (f:ℝ → ℂ) → (∀ u, u ≤ 0 → v u = 0) → (∀ u, u ≤ 0 → f u = 0) →
          let I := liveDetunings R D K
          let B := C*(‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖)
          RowEstimates ε L R 1 l (2*unequalQ n) j ℓ χ (retainedIntermediate l n)
            E₀ E₁ C₁ C₀ ρ η v f I B B ∧
          ∀ m ∈ Finset.Ioc n N, RowEstimates ε L R (unequalQ m) (1/2) 2 j ℓ χ retainedShell
            E₀ E₁ C₁ C₀ ρ η v f (cappedBands I H m) B B) :
    ∀ dim : ℕ, 1 ≤ dim → dim ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=dim) ε hR‖ ≤ C := by
  obtain ⟨c₁,hc₁,hc₂,hLow⟩ := retained_relative_low he
  apply upper_from_relative_and_scalar he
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

#check upper_from_retained_rows
#print axioms upper_from_retained_rows
end Flandrin.InverseCutoff
