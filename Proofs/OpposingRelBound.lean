module
public import OpposingRelOuter

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ : ℝ}

/-- The positive low block needs only the scalar estimate off the
strip. Both exterior spatial pieces and every inactive shell have
already been absorbed, uniformly in M. -/
theorem retained_relative_low_from_outer (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀)
    (he : 0 < e) (hp : Panel a b c d r) :
    ∃ c₁ K : ℝ, 0 < c₁ ∧ c₁ ≤ 1/24 ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (ψE χ : ℝ → ℝ) (H : VAmplitude),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ c₁ →
        0 < l → 4*shearB e*l ≤ c₀ →
        ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ChartMask a b c d H →
        LowOuterBounds e δ s T a K L c₀ l j ψE χ H →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 1 ≤ M,
          ‖block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hM)) M j χ
            (retainedRelativeLow e M l L c₀)‖ ≤ C := by
  obtain ⟨c₁,K,hd,hc₁,hK,hu⟩ := retained_relative_low_from_residual w he hp
  refine ⟨c₁,K,hd,hc₁,hK,?_⟩
  intro j L c₀ l ψE χ H hj hL hc hc' hl hsmall hE hχ hχu hχs hh ho
  have hL' : 0 < L := by linarith [shearB_one_le e]
  have hl' : l ≤ 1/16 := by nlinarith [shearB_one_le e]
  exact hu j L c₀ l ψE χ H hj hL hc hc' hl hsmall hE hχ hχu hχs hh
    (low_residual_from_outer hp hh he w.large.large hL' hl' hc (hc'.trans hc₁) hj
      hχ.continuous hE.continuous hχs ho)

#print axioms retained_relative_low_from_outer
end Flandrin.OpposingTemporal.Stationary.Low
