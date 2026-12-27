module
public import OpposingLowCroppedCartesian

@[expose] public section

/-! Only the product with the actual dyadic partition needs the
closed z-support required by the analytic chart. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ M K a₁ c₁ c₀ : ℝ}

theorem cropped_square_reduction (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀)
    (he : 0 < e) (hp : Panel a b c d r) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ τ₀ : ℝ) (ψ ψE χ : ℝ → ℝ) (H : VAmplitude),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1 → 5*c₀ ≤ δ₀ → 3*c₀ ≤ d₀ →
        τ₀ ≤ 1/4 → 2*τ₀ ≤ δ₀ → (∀ x, τ₀ < x → ψ x = 0) →
        (∀ x, ψ x ∈ Icc (0:ℝ) 1) → ContDiff ℝ ∞ ψ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ChartMask a b c d (actualChart H) →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
          ∀ (a₁ c₁ : ℝ) (I : Finset ℤ) (J : Finset Triple),
          (∀ i ∈ I, dyadic i ≤ d₀ ∧ 2*dyadic i ≤ 1 ∧ 2*dyadic i ≤ a₁ ∧
            2*dyadic i*(3*c₀) ≤ c₁) → (∀ i ∈ I, 1 ≤ M*dyadic i) →
          (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ) →
          (∀ p ∈ J, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) →
          let m := fun i => actualShell e M a₁ c₁ L c₀ ψ (dyadic i)
          ∀ D : ℝ, SquarePair I (fun i ℓ v f =>
            retainedLowPair e M (dyadic i) s T 1 j χ (m i) ℓ (v:Data ℝ) (f:Data ℝ) -
             scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i (ℓ+1) v (tinyUpper M i f)) D →
          ‖∑ i ∈ I, lowBlocks e hM j χ m i‖ ≤
            C + 2*(overlapFactor k*D + ∑ i ∈ I, ‖exteriorBlocks e hM j χ m s a₀ R₀ T i‖) := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := cropped_cartesian_sum hp e upperSymbol w.large.inner w.large.outer
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ τ₀ ψ ψE χ H hj hL hc₀ hc₁ hcδ hcd hτ₀ hτδ hτsupp hψ hτ hE hχ hs hh
  obtain ⟨C,hC,A,V,hV,hrep,hbound⟩ := hu j L c₀ τ₀ actualBump ψ ψE _ (actualChart H)
    hL hc₀ hc₁ hcδ hτ₀ hτδ actualBump_plateau hτsupp hτ hE (Complex.ofRealCLM.contDiff.comp hχ) hh
  obtain ⟨P,hP,k,hred⟩ := physical_retained_reduction w he hj hχ.continuous hs
  refine ⟨2*C+P,by positivity,k,?_⟩
  intro M hM hM' a₁ c₁ I J hq hq' hJ hsc m D herr
  have hd' := w.large.within.trans w.window.initial.band.small
  have hsc' (p) (hp : p ∈ J) := LargeDetuning.of_dyadic hM' p (hsc p hp).1 (hsc p hp).2
  have hm (i) (hi : i ∈ I) : LowMask (paperB e) (dyadic i) d₀ (m i) :=
    actualShell_low (dyadic_pos i) (hq i hi).2.1 hc₀ hc₁ hcd hτ.continuous hψ
  refine ((hred M hM hM').2 I m (fun i hi => (hq i hi).1) hq' hm
    (C+overlapFactor k*D) _ le_rfl ?_).trans_eq (by ring)
  intro B hB
  refine square_error_synthesis (A:=croppedBlocks A upperSymbol) he hM one_pos hχ.continuous hd' (fun i hi => (hq i hi).1)
    hm (fun p hp => (hJ p hp).1) (fun p hp => hV _ (hsc' p hp)) herr ?_ hB (hred M hM hM').1
    (hbound M hM' J hsc B hB)
  intro i hi ℓ v f
  have hev : scalarFiberPair (literalBand e c₀ L j (Complex.ofRealCLM ∘ χ)
      actualBump ψ ψE (actualChart H)) M J i (ℓ+1) v (tinyUpper M i f) =
      scalarFiberPair (actualBand e a₁ c₁ L c₀ j χ ψ ψE H) M J i (ℓ+1) v (tinyUpper M i f) := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hp,_⟩ := Finset.mem_filter.mp hp
    obtain ⟨hm,het⟩ := hJ p hp
    obtain ⟨hd₁,hd₂,ha,hc⟩ := hq p.1 hm
    have ha' : 2*|(dyadicParams M p).eta| ≤ δ := by
      change 2*|dyadic p.2.1| ≤ δ
      rwa [abs_of_pos (dyadic_pos _)]
    have hzero := actualBand_eq (s:=dyadicParams M p) (L:=L) (ψ:=ψ)
      w.window.initial.band hM' (dyadic_pos _) hd₂ (hd₁.trans w.large.within) ha' ha hc
      hc₀ hc₁ j (ℓ+1) (Complex.ofRealCLM ∘ χ) H ψE
    rw [show literalBand e c₀ L j (Complex.ofRealCLM ∘ χ) actualBump ψ ψE (actualChart H)
      (dyadicParams M p) (ℓ+1) = actualBand e a₁ c₁ L c₀ j χ ψ ψE H (dyadicParams M p)
        (ℓ+1) from funext fun u => funext (hzero u)]
  rw [scalarFiberPair_eq (fun p hp n => hrep _ (hsc' p hp) n)] at hev
  rw [radialFiber_upperSymbol,hev]

end Flandrin.OpposingTemporal.Stationary.Low
