module
public import PaperOneCapped
public import OpposingWideEndpoint
public import OpposingRadialCap

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open Flandrin.OpposingTemporal.Stationary.Low Flandrin.OpposingGlobal.Swap
open scoped Real ContDiff SchwartzMap

/-- Two estimates suffice. The first concerns the relative low block.
The second is a scalar estimate at a fixed harmonic degree on the
capped rows. Its constant is uniform in the degree. -/
theorem upper_from_relative_and_scalar {ε : ℝ} (he : 0 < ε)
    (hInputs : ∀ n j : ℕ, j ≤ 2 →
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
            B * (‖v.toLp 2 volume‖ * ‖f.toLp 2 volume‖)) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  apply upper_from_capped he
  intro n j hj
  obtain ⟨l,L,c,E₀,E₁,C₁,C₀,ρ,η,H,D₀,δ₀,hl,hl',hLl,hL,hc,hc',hsmall,
      hE,hE',hC,hρ,hρ₁,hρ₂,hη,hH,hD₀,hδ₀,hData⟩ := hInputs n j hj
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

#check upper_from_relative_and_scalar
#print axioms upper_from_relative_and_scalar
end Flandrin.InverseCutoff
