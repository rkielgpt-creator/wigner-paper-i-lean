module
public import OpposingProfileScalar
public import OpposingLowCroppedComparable

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {e δ s T L c₀ l : ℝ} {j : ℕ} {χ : ℝ → ℝ}

theorem profile_complete_grid (he : 0 < e) (hs : 0 < s) (hT : 0 < T)
    (hL : 16*shearB e ≤ L) (hc : 0 < c₀) (hc' : c₀ ≤ 1/24)
    (hcδ : 12*c₀ ≤ δ) (hl' : l ≤ 1/16) (hj : j ≤ 2) (hχ : Continuous χ)
    (hz : tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e))) :
    CompleteLowGrid e δ s T L c₀ l j (fun _ => 1) χ (shellProfile s T) := by
  intro M hM I hI
  obtain ⟨G⟩ := profile_grid_exists (zero_lt_one.trans_le hM) hT hc hcδ
  refine ⟨profileTriples G I,profile_triples_bounds G I,?_⟩
  intro ψ m i hi ℓ v f hf
  have hψ : Continuous ψ :=
    retained_cut_smooth.continuous.comp (show Continuous (fun τ : ℝ => τ/l) by fun_prop)
  exact profile_scalar_partition G hi hs hT he hM (by linarith [(hI i hi).2]) hL hc hc'
    hψ (fun _ => retained_cut_range _) hj hχ hz ℓ v f hf

/-- The remaining low estimate only uses the comparable side
η < Kρ of the finite harmonic grid, with an explicit smooth profile. -/
theorem retained_relative_low_profiled {μ A₀ a₀ R₀ d₀ u₀ v₀ : ℝ}
    (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀) (he : 0 < e) :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ c₁ ≤ 1/24 ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (χ : ℝ → ℝ),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ c₁ →
        0 < l → 4*shearB e*l ≤ c₀ →
        ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ComparableSquare e δ K L c₀ l j (fun _ => 1) χ (shellProfile s T) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 1 ≤ M,
          ‖block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hM)) M j χ
            (retainedRelativeLow e M l L c₀)‖ ≤ C := by
  obtain ⟨r,hp⟩ := profile_panel w.large.small w.large.large
  obtain ⟨c,K,hc,hc',hK,hu⟩ := retained_relative_low_from_comparable w he hp
  have hd := w.large.threshold.trans_le w.large.within
  refine ⟨min c (δ/12),K,lt_min hc (by positivity),(min_le_left _ _).trans hc',hK,?_⟩
  intro j L c₀ l χ hj hL h₀ h₁ hl hsmall hχ hb hz hq
  have hcap := h₁.trans (min_le_left _ _)
  have hδ : 12*c₀ ≤ δ := by linarith only [h₁.trans (min_le_right _ _)]
  have hl' : l ≤ 1/16 := by nlinarith [shearB_one_le e,hcap.trans hc']
  exact hu j L c₀ l _ χ _ hj hL h₀ hcap hl hsmall contDiff_const hχ hb hz
    (profile_chart w.large.small w.large.large)
    (profile_complete_grid he w.large.small w.large.large hL h₀ (hcap.trans hc')
      hδ hl' hj hχ.continuous hz) hq

#print axioms profile_complete_grid
#print axioms retained_relative_low_profiled
end Flandrin.OpposingTemporal.Stationary.Low
