module
public import OpposingProfileComplete
public import OpposingLowBandRemaining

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

theorem retained_relative_low_remaining {μ A₀ a₀ R₀ d₀ u₀ v₀ : ℝ}
    (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀) (he : 0 < e) :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ c₁ ≤ 1/24 ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (χ : ℝ → ℝ),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ c₁ →
        0 < l → 4*shearB e*l ≤ c₀ →
        ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        RemainingComparableSquare e δ K L c₀ l j (fun _ => 1) χ (shellProfile s T) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 1 ≤ M,
          ‖block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hM)) M j χ
            (retainedRelativeLow e M l L c₀)‖ ≤ C := by
  obtain ⟨c,K,hc,hc',hK,hu⟩ := retained_relative_low_profiled w he
  refine ⟨c,K,hc,hc',hK,?_⟩
  intro j L c₀ l χ hj hL h₀ h₁ hl hsmall hχ hb hz hq
  obtain ⟨r,hp⟩ := profile_panel w.large.small w.large.large
  have hl' : l ≤ 1/16 := by nlinarith [shearB_one_le e,h₁.trans hc']
  exact hu j L c₀ l χ hj hL h₀ h₁ hl hsmall hχ hb hz
    (comparable_square_of_remaining hp (profile_chart w.large.small w.large.large)
      he hj hχ.continuous continuous_const hz h₀ (h₁.trans hc') hl' (by linarith) hq)

end Flandrin.OpposingTemporal.Stationary.Low
