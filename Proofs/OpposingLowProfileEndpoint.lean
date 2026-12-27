module
public import OpposingLowProfileReduction

@[expose] public section

/-! The original retained low factor times the central complement and
the relative detuning gate. This bound chooses the entire q-grid
internally and applies the large-detuning estimate. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ : ℝ}

theorem retained_relative_low_profile (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀)
    (he : 0 < e) (hp : Panel a b c d r) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (ψE χ : ℝ → ℝ) (H : VAmplitude),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1/24 → 5*c₀ ≤ δ₀ → 3*c₀ ≤ d₀ →
        0 < l → l ≤ 1/16 → 4*l ≤ δ₀ → 4*l ≤ d₀ →
        ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ChartMask a b c d (actualChart H) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
          ∃ I : Finset ℤ, (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) ∧
          ∀ J : Finset Triple, (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ) →
          (∀ p ∈ J, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) →
          let ψ := fun τ => retainedCut (τ/l)
          let m := fun i => actualShell e M (1/2) l L c₀ ψ (dyadic i)
          ∀ (W : ℝ) (D : ℤ → ℝ), 0 < W → (∀ i ∈ I, 0 ≤ D i) →
          (∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
            ‖retainedLowPair e M (dyadic i) s T W j χ (m i) ℓ (v:Data ℝ) (f:Data ℝ) -
             scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v f‖ ≤
               D i * (‖v‖ * ‖f‖)) →
          ‖block 4 e (one_div_pos.mpr hM) M j χ (retainedRelativeLow e M l L c₀)‖ ≤
            C + 2*((∑ i ∈ I, D i) + ∑ i ∈ I, ‖exteriorBlocks e hM j χ m s a₀ R₀ T i‖) := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := profile_scalar_reduction w he hp
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ l ψE χ H hj hL hc hc' hδ hcd hl hl' hlδ hld hE hχ hχu hχs hh
  let ψ := fun τ : ℝ => retainedCut (τ/l)
  have hψ : ∀ x, 2*l < x → ψ x = 0 := by
    intro x hx
    apply retained_cut_zero
    rw [abs_of_pos (div_pos (by linarith) hl),le_div_iff₀ hl]
    exact hx.le
  have hp' : ContDiff ℝ ∞ ψ :=
    retained_cut_smooth.comp (show ContDiff ℝ ∞ (fun x : ℝ => x/l) by fun_prop)
  have h1 : c₀ ≤ 1 := by linarith
  obtain ⟨C,hC,h⟩ := hu j L c₀ (2*l) ψ ψE χ H hj hL hc h1 hδ hcd (by linarith)
    (by linarith) hψ (fun _ => retained_cut_range _) hp' hE hχ hχs hh
  refine ⟨C,hC,?_⟩
  intro M hM hM'
  obtain ⟨I,hI,hs⟩ := actualLow_grid (a:=1/2) (c:=l) hM (by positivity) hc h1 hL hψ
  have hb := actualLow_block_sum he hM hM' hj hχ.continuous hχu hχs
    (I:=I) (L:=L) (fun p => (hs p).trans (actualLow_retained hM' hl hl' hc hc' p))
  refine ⟨I,fun i hi => ⟨(hI i hi).1,by linarith [(hI i hi).2]⟩,?_⟩
  intro J hJ hj'
  rw [← hb]
  refine h M hM hM' (1/2) l I J ?_ (fun i hi => (hI i hi).1) hJ hj'
  intro i hi
  have hq := (hI i hi).2
  have hq' := dyadic_pos i
  exact ⟨by linarith,by linarith,by linarith,by nlinarith⟩

end Flandrin.OpposingTemporal.Stationary.Low
