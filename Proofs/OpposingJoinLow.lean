module
public import OpposingJoinSquare

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

theorem low_of_squares {e : ℝ} (he : 0 < e)
    (hall : ∀ {a b c d K r : ℝ}, Panel a b c d r → 1 ≤ K → UniformSquare a b c d e K) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ c₁ ≤ 1/24 ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (χ : ℝ → ℝ),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ c₁ →
        0 < l → 4*shearB e*l ≤ c₀ →
        ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 1 ≤ M,
          ‖block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hM)) M j χ
            (retainedRelativeLow e M l L c₀)‖ ≤ C := by
  obtain ⟨δ,μ,A,a,R,hw⟩ := low_window e
  obtain ⟨s,T,d,u,v,w⟩ := retained_windows (ε:=e) hw
  obtain ⟨r,hp⟩ := profile_panel w.large.small w.large.large
  obtain ⟨c,K,hc,hc',hK,hu⟩ := retained_relative_low_profiled w he
  obtain ⟨t,ht,hf⟩ := family_square hw.initial.band (profile_chart w.large.small w.large.large)
    (hall hp hK)
  refine ⟨min c (t/5),lt_min hc (by positivity),(min_le_left _ _).trans hc',?_⟩
  intro j L c₀ l χ hj hL h₀ h₁ hl hsmall hχ hb hz
  have hlc : 4*l ≤ c₀ := by nlinarith [shearB_one_le e]
  have hc₀ := h₁.trans (min_le_left _ _)
  have hc₁ := h₁.trans (min_le_right _ _)
  have hl' : l ≤ 1/16 := by linarith
  exact hu j L c₀ l χ hj hL h₀ hc₀ hl hsmall hχ hb hz
    (hf j L c₀ l χ hL h₀ (hc₀.trans hc') hl hl' (by linarith) (by linarith) hχ)

end Flandrin.OpposingTemporal.Stationary.Low
