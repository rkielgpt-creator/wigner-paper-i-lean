module
public import OpposingLowTinySplit

@[expose] public section

/-! The retained low-frequency bound with a positive lower endpoint
for the input energy. The sum of all omitted tails has been absorbed
into the uniform constant. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ : ℝ}

theorem retained_relative_low_truncated (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀)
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
            ‖retainedLowPair e M (dyadic i) s T 1 j χ (m i) ℓ (v:Data ℝ) (f:Data ℝ) -
             scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v f‖ ≤
               D i * (‖v‖ * ‖f‖)) →
          ‖block 4 e (one_div_pos.mpr hM) M j χ (retainedRelativeLow e M l L c₀)‖ ≤
            C + 2*((∑ i ∈ I, D i) + ∑ i ∈ I, ‖exteriorBlocks e hM j χ m s a₀ R₀ T i‖) := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := retained_relative_low_reduction w he hp
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ l ψE χ H hj hL hc hc' hδ hcd hl hl' hlδ hld hE hχ hχu hχs hh
  obtain ⟨C,hC,hr⟩ := hu j L c₀ l ψE χ H hj hL hc hc' hδ hcd hl hl' hlδ hld hE hχ hχu hχs hh
  obtain ⟨B,hB,hb⟩ := tiny_low_gain hj hχ.continuous hχs s w.large.large
  refine ⟨C+4*B,by positivity,?_⟩
  intro M hM hM'
  obtain ⟨I,hI,hi⟩ := hr M hM hM'
  refine ⟨I,hI,?_⟩
  intro J hJ hj' ht ψ m D hD herr
  let R := fun i => B * (M * dyadic i)⁻¹
  have hs : ∑ i ∈ I, R i ≤ B*2 := by
    refine sum_low_dyadic (fun i h => (hI i h).1) hB R ?_
    intro i _ n hn
    unfold R
    rw [one_div,inv_pow]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hn) hB
  have hR (i) (h : i ∈ I) : 0 ≤ R i + D i := by
    have := dyadic_pos i
    exact add_nonneg (by unfold R; positivity) (hD i h)
  have hd₀ := w.large.within.trans w.window.initial.band.small
  have hz (i) (h : i ∈ I) (ℓ : ℕ) (v f : positiveEnergy) :
      ‖retainedLowPair e M (dyadic i) s T 1 j χ (m i) ℓ (v:Data ℝ) (f:Data ℝ) -
        scalarFiberPair (actualBand e (1/2) l L c₀ j χ ψ ψE H) M J i (ℓ+1) v f‖ ≤
        (R i + D i) * (‖v‖ * ‖f‖) := by
    obtain ⟨g,k,hg,hk,hf,hg',hk',heq⟩ := tiny_split f (tinyEnergy M (dyadic i))
    have hq := dyadic_pos i
    have hq' : 2*dyadic i ≤ 1 := by linarith [(hI i h).2]
    have hq'' : dyadic i ≤ 1 := by linarith
    have hψ : Continuous ψ :=
      retained_cut_smooth.continuous.comp (show Continuous (fun τ : ℝ => τ/l) by fun_prop)
    have hm : Flandrin.OpposingCutoff.Small.LowMask (paperB e) (dyadic i) d₀ (m i) :=
      actualShell_low hq hq' hc (by linarith) hcd hψ (fun _ => retained_cut_range _)
    have h₁ := hb M _ _ hM' hq hq'' hd₀ _ hm ℓ v g hg'
    have h₂ := herr i h ℓ v k hk'
    rw [actualFiber_restrict hh _ _ _ _ _ _ _ _ _ hM ht _ _ _ _ _ heq] at h₂
    have h₃ := retained_low_add hm he hM hq hq'' hd₀ hχ.continuous s T j ℓ v g k
    rw [← hf] at h₃
    rw [h₃,add_sub_assoc,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (h₁.trans ?_) (h₂.trans ?_))
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg (norm_nonneg _))
        (by positivity)
    · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hk (norm_nonneg _)) (hD i h)
  refine (hi J hJ hj' 1 (fun i => R i + D i) one_pos hR hz).trans ?_
  rw [Finset.sum_add_distrib]
  linarith only [hs]

end Flandrin.OpposingTemporal.Stationary.Low
