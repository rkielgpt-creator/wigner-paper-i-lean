module
public import OpposingLowSquareEndpoint
public import OpposingLowSquareTiny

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

theorem retained_relative_low_square_truncated (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀)
    (he : 0 < e) (hp : Panel a b c d r) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ l : ℝ) (ψE χ : ℝ → ℝ) (H : VAmplitude),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1/24 → 5*c₀ ≤ δ₀ → 3*c₀ ≤ d₀ →
        0 < l → l ≤ 1/16 → 4*l ≤ δ₀ → 4*l ≤ d₀ →
        ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ → (∀ x, χ x ∈ Icc (0:ℝ) 1) →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ChartMask a b c d (actualChart H) →
        ∃ C : ℝ, 0 ≤ C ∧ ∃ k : ℕ, ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
          ∃ I : Finset ℤ, (∀ i ∈ I, 1 ≤ M*dyadic i ∧ dyadic i ≤ 4*l) ∧
          ∀ J : Finset Triple, (∀ p ∈ J, p.1 ∈ I ∧ 2*dyadic p.2.1 ≤ δ) →
          (∀ p ∈ J, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) →
          (∀ p ∈ J, tinyEnergy M (dyadic p.1) ≤ inputScale (dyadicParams M p)*a) →
          let ψ := fun τ => retainedCut (τ/l)
          let m := fun i => actualShell e M (1/2) l L c₀ ψ (dyadic i)
          ∀ D : ℝ, SquarePair I (fun i ℓ v f =>
            retainedLowPair e M (dyadic i) s T 1 j χ (m i) ℓ (v:Data ℝ) (tinyUpper M i f:Data ℝ) -
             scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v (tinyUpper M i f)) D →
          ‖block 4 e (one_div_pos.mpr hM) M j χ (retainedRelativeLow e M l L c₀)‖ ≤
            C + 2*(overlapFactor k*D + ∑ i ∈ I, ‖exteriorBlocks e hM j χ m s a₀ R₀ T i‖) := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := retained_relative_low_square w he hp
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ l ψE χ H hj hL hc hc' hδ hcd hl hl' hlδ hld hE hχ hχu hχs hh
  obtain ⟨C,hC,k,hr⟩ := hu j L c₀ l ψE χ H hj hL hc hc' hδ hcd hl hl' hlδ hld hE hχ hχu hχs hh
  obtain ⟨B,hB,hb⟩ := tiny_low_gain hj hχ.continuous hχs s w.large.large
  have hk : 0 ≤ overlapFactor k := Real.sqrt_nonneg _
  refine ⟨C+4*overlapFactor k*B,by positivity,k,?_⟩
  intro M hM hM'
  obtain ⟨I,hI,hi⟩ := hr M hM hM'
  refine ⟨I,hI,?_⟩
  intro J hJ hj' ht ψ m D herr
  let R := fun i => B * (M * dyadic i)⁻¹
  have hs : ∑ i ∈ I, R i ≤ B*2 := by
    refine sum_low_dyadic (fun i h => (hI i h).1) hB R ?_
    intro i _ n hn
    unfold R
    rw [one_div,inv_pow]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hn) hB
  have hR (i) (_ : i ∈ I) : 0 ≤ R i := by
    have := dyadic_pos i
    unfold R; positivity
  have hd₀ := w.large.within.trans w.window.initial.band.small
  have hm (i) (h : i ∈ I) : Flandrin.OpposingCutoff.Small.LowMask (paperB e)
      (dyadic i) d₀ (m i) := by
    have hψ : Continuous ψ :=
      retained_cut_smooth.continuous.comp (show Continuous (fun τ : ℝ => τ/l) by fun_prop)
    exact actualShell_low (dyadic_pos _) (by linarith [(hI i h).2]) hc (by linarith) hcd
      hψ (fun _ => retained_cut_range _)
  let G := fun i ℓ (v f : positiveEnergy) =>
    retainedLowPair e M (dyadic i) s T 1 j χ (m i) ℓ (v:Data ℝ) (tinyLower M i f:Data ℝ)
  have hG : SquarePair I G (B*2) := by
    refine (SquarePair.of_absolute hR ?_).mono hs
    intro i h ℓ v f
    obtain ⟨hg,_,_,hg',_,_⟩ := tiny_sections M i f
    have hq : dyadic i ≤ 1 := by linarith [(hI i h).2]
    refine (hb M _ _ hM' (dyadic_pos _) hq hd₀ _ (hm i h) ℓ v _ hg').trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (norm_nonneg _)) (hR i h)
  refine (hi J hJ hj' (B*2+D) ?_).trans_eq (by ring)
  refine (hG.add herr).congr ?_
  intro i h ℓ v f
  obtain ⟨_,_,hf,_,_,heq⟩ := tiny_sections M i f
  have hq : dyadic i ≤ 1 := by linarith [(hI i h).2]
  have h₃ := retained_low_add (hm i h) he hM (dyadic_pos _) hq hd₀ hχ.continuous s T j ℓ v
    (tinyLower M i f) (tinyUpper M i f)
  rw [← hf] at h₃
  rw [actual_profile_restrict hh _ _ _ _ _ _ _ _ _ hM ht _ _ _ _ _ heq,h₃,add_sub_assoc]

end Flandrin.OpposingTemporal.Stationary.Low
