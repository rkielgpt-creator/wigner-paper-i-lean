module
public import OpposingLowTimeResidual

@[expose] public section

/-! The exact physical low bound after absorption of the tiny input
and large-detuning blocks. Only an explicit residual energy-time
integral and the exterior block norms appear on the right. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ : ℝ}

theorem retained_relative_low_residual (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀)
    (he : 0 < e) (hp : Panel a b c d r) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (ψE χ : ℝ → ℝ) (H : VAmplitude),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1/24 → 5*c₀ ≤ δ₀ → 3*c₀ ≤ d₀ →
        0 < l → l ≤ 1/16 → 4*l ≤ δ₀ → 4*l ≤ d₀ →
        ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ChartMask a b c d H →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
          ∃ I : Finset ℤ, (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) ∧
          ∀ J : Finset Triple, (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ) →
          (∀ p ∈ J, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) →
          (∀ p ∈ J, tinyEnergy M (dyadic p.1) ≤ inputScale (dyadicParams M p)*a) →
          let ψ := fun τ => retainedCut (τ/l)
          let m := fun i => actualShell e M (1/2) l L c₀ ψ (dyadic i)
          ∀ (D : ℤ → ℝ), (∀ i ∈ I, 0 ≤ D i) →
          (∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
            (∀ᵐ V, V < tinyEnergy M (dyadic i) → (f:Data ℝ) V = 0) →
            ‖residualPair e M s T j χ (m i) ℓ ψE H J i v f‖ ≤ D i * (‖v‖ * ‖f‖)) →
          ‖block 4 e (one_div_pos.mpr hM) M j χ (retainedRelativeLow e M l L c₀)‖ ≤
            C + 2*((∑ i ∈ I, D i) + ∑ i ∈ I, ‖exteriorBlocks e hM j χ m s a₀ R₀ T i‖) := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := retained_relative_low_truncated w he hp
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ l ψE χ H hj hL hc hc' hδ hcd hl hl' hlδ hld hE hχ hχu hχs hh
  obtain ⟨C,hC,hr⟩ := hu j L c₀ l ψE χ H hj hL hc hc' hδ hcd hl hl' hlδ hld hE hχ hχu hχs hh
  refine ⟨C,hC,?_⟩
  intro M hM hM'
  obtain ⟨I,hI,hi⟩ := hr M hM hM'
  refine ⟨I,hI,?_⟩
  intro J hJ hj' ht ψ m D hD herr
  refine hi J hJ hj' ht D hD ?_
  intro i h ℓ v f hf
  have hq : 2*dyadic i ≤ 1 := by linarith [(hI i h).2]
  have hψ : Continuous ψ :=
    retained_cut_smooth.continuous.comp (show Continuous (fun τ : ℝ => τ/l) by fun_prop)
  have hm : Flandrin.OpposingCutoff.Small.LowMask (paperB e) (dyadic i) d₀ (m i) :=
    actualShell_low (dyadic_pos _) hq hc (by linarith) hcd hψ (fun _ => retained_cut_range _)
  have hd₀ := w.large.within.trans w.window.initial.band.small
  have hx := actual_residual_pair hp hh he hM' w.large.large hd₀ hj hχ.continuous hE.continuous
    hχs J (fun p h => (hj' p h).1) i (by linarith) hm s ℓ v f
  exact (congrArg norm hx).trans_le (herr i h ℓ v f hf)

end Flandrin.OpposingTemporal.Stationary.Low
