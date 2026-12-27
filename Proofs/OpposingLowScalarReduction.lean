module
public import OpposingLowScalarSynthesis

@[expose] public section

/-! The physical low sum after subtracting any finite selection of
large-detuning bands. The two remaining errors are the absolute exterior
norm and a scalar pairing comparison at each q. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀ M K : ℝ}

def scalarFiberPair (G : Params → ℕ → ℝ → ℝ → ℂ) (M : ℝ) (J : Finset Triple)
    (i : ℤ) (n : ℕ) (v f : Data ℝ) : ℂ :=
  ∑ p ∈ J with p.1 = i, ∫ u, conj (v u) * energyAction (G (dyadicParams M p) n) f u

theorem scalarFiberPair_eq {G : Params → ℕ → ℝ → ℝ → ℂ}
    {A : Params → ℕ → Operator ℝ} {J : Finset Triple}
    (h : ∀ p ∈ J, ∀ n, Represents (G (dyadicParams M p) n) (A (dyadicParams M p) n))
    (i : ℤ) (n : ℕ) (v f : Data ℝ) :
    scalarFiberPair G M J i n v f = ⟪v,radialFiber A M J i n f⟫_ℂ := by
  rw [scalarFiberPair,radialFiber,op_sum_apply,inner_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h p (Finset.mem_filter.mp hp).1 n f] with u hu
  rw [hu,RCLike.inner_apply']

theorem literal_low_scalar_reduction (w : RetainedWindows e δ μ A₀ a₀ R₀ s T d₀ u₀ v₀)
    (he : 0 < e) (hp : Panel a b c d r) :
    ∃ δ₀ K : ℝ, 0 < δ₀ ∧ 1 ≤ K ∧
      ∀ (j : ℕ) (L c₀ τ₀ : ℝ) (ζ ψτ ψE χ : ℝ → ℝ) (H : VAmplitude),
        j ≤ 2 → 16*shearB e ≤ L → 0 < c₀ → c₀ ≤ 1 → 5*c₀ ≤ δ₀ → τ₀ ≤ 1/4 → 2*τ₀ ≤ δ₀ →
        LowPlateauDot ζ → (∀ x, τ₀ < x → ψτ x = 0) →
        ContDiff ℝ ∞ ψτ → ContDiff ℝ ∞ ψE → ContDiff ℝ ∞ χ →
        tsupport χ ⊆ Icc (-(1/(16*shearB e))) (1/(16*shearB e)) →
        ChartMask a b c d H →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
          ∀ (I : Finset ℤ) (m : ℤ → ℝ × ℝ → ℂ) (J : Finset Triple),
          (∀ i ∈ I, dyadic i ≤ d₀) → (∀ i ∈ I, 1 ≤ M*dyadic i) →
          (∀ i ∈ I, LowMask (paperB e) (dyadic i) d₀ (m i)) →
          (∀ p ∈ J, p.1 ∈ I) →
          (∀ p ∈ J, dyadic p.2.2 ≤ 1 ∧ K*dyadic p.2.2 ≤ dyadic p.2.1) →
          ∀ (W : ℝ) (D : ℤ → ℝ), 0 < W → (∀ i ∈ I, 0 ≤ D i) →
          (∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
            ‖retainedLowPair e M (dyadic i) s T W j χ (m i) ℓ (v:Data ℝ) (f:Data ℝ) -
             scalarFiberPair (literalBand e c₀ L j (Complex.ofRealCLM ∘ χ) ζ ψτ ψE H)
              M J i (ℓ+1) v f‖ ≤ D i * (‖v‖ * ‖f‖)) →
          ‖∑ i ∈ I, lowBlocks e hM j χ m i‖ ≤
            C + 2*((∑ i ∈ I, D i) + ∑ i ∈ I, ‖exteriorBlocks e hM j χ m s a₀ R₀ T i‖) := by
  obtain ⟨δ₀,K,hd,hK,hu⟩ := literal_cartesian_sum hp e w.large.inner w.large.outer
  refine ⟨δ₀,K,hd,hK,?_⟩
  intro j L c₀ τ₀ ζ ψτ ψE χ H hj hL hc₀ hc₁ hcδ hτ₀ hτδ hζ hτsupp hτ hE hχ hs hh
  obtain ⟨C,hC,A,V,hV,hrep,_,hbound⟩ := hu j L c₀ τ₀ ζ ψτ ψE _ H hL hc₀ hc₁ hcδ hτ₀ hτδ
    hζ hτsupp hτ hE (Complex.ofRealCLM.contDiff.comp hχ) hh
  obtain ⟨P,hP,_,hred⟩ := physical_retained_reduction w he hj hχ.continuous hs
  refine ⟨2*C+P,by positivity,?_⟩
  intro M hM hM' I m J hq hq' hm hJ hsc W D hW hD herr
  have hd' := w.large.within.trans w.window.initial.band.small
  have hsc' (p) (hp : p ∈ J) := LargeDetuning.of_dyadic hM' p (hsc p hp).1 (hsc p hp).2
  have hs' (i) (hi : i ∈ I) : ScalarError e M (dyadic i) s T W j χ (m i) (radialFiber A M J i) (D i) := by
    refine ⟨hD i hi,?_⟩
    intro ℓ v f
    have h := herr i hi ℓ v f
    rwa [scalarFiberPair_eq (fun p hp n => hrep _ (hsc' p hp) n)] at h
  refine ((hred M hM hM').2 I m hq hq' hm (C+∑ i ∈ I,D i) _ le_rfl ?_).trans_eq (by ring)
  intro B hB
  exact scalar_error_synthesis he hM hW hχ.continuous hd' hq hm hJ
    (fun p hp => hV _ (hsc' p hp)) hs' hB (hbound M hM' J hsc B hB)

end Flandrin.OpposingTemporal.Stationary.Low
