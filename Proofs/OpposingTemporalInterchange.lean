module
public import OpposingTemporalScale

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Interchange the angular output transform
with the input integral, on a continuous compactly supported kernel.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real FourierTransform Set
open Flandrin.OpposingCutoff
open scoped SchwartzMap InnerProductSpace ComplexConjugate
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d L : ℝ} {K : ℝ → ℝ → ℂ}

theorem kernel_output (hc : Continuous (Function.uncurry K))
    (hk : ∀ t ∉ Icc c d, ∀ w ∈ Icc a b, K t w = 0) (u : energy a b) :
    Continuous (applyKernel K u) ∧ HasCompactSupport (applyKernel K u) := by
  obtain ⟨F,hF,he⟩ := vector_continuous a b hc
  constructor
  · rw [apply_eq he]
    exact hF.inner continuous_const
  · apply HasCompactSupport.intro isCompact_Icc
    intro t ht
    have h₀ (w : Icc a b) : K t w = 0 := hk t ht w w.property
    simp only [applyKernel,h₀,zero_mul,integral_zero]

theorem angular_apply (L : ℝ) (hc : Continuous (Function.uncurry K))
    (hk : ∀ t ∉ Icc c d, ∀ w ∈ Icc a b, K t w = 0) (u : energy a b) (x : ℝ) :
    angular L (applyKernel K u) x =
      ∫ w : Icc a b, angular L (fun t => K t w) x * u w := by
  have : IsFiniteMeasureOnCompacts (volume : Measure (Icc a b)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (s := Icc c d ×ˢ Icc a b) hc.continuousOn
  let F (t : ℝ) (w : Icc a b) := wave (-L*x*t) * (K t w * u w)
  have hW : Continuous (fun p : ℝ × Icc a b => wave (-L*x*p.1)) :=
    wave_continuous.comp (by fun_prop)
  have hK : Continuous (fun p : ℝ × Icc a b => K p.1 p.2) :=
    hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd))
  have hi : Integrable (Function.uncurry F) (volume.prod volume) := by
    have h₁ : Integrable ((Icc c d).indicator (fun _ => B)) :=
      (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by simp))
    have h₂ := (Lp.memLp u).integrable (by norm_num)
    refine (h₁.mul_prod h₂.norm).mono' (hW.aestronglyMeasurable.mul
      (hK.aestronglyMeasurable.mul h₂.aestronglyMeasurable.comp_snd)) ?_
    refine ae_of_all _ fun p => ?_
    change ‖F p.1 p.2‖ ≤ _
    simp only [F,norm_mul,norm_wave,one_mul]
    by_cases hp : p.1 ∈ Icc c d
    · rw [indicator_of_mem hp]
      exact mul_le_mul_of_nonneg_right (hB (p.1,p.2) ⟨hp,p.2.property⟩) (norm_nonneg _)
    · rw [indicator_of_notMem hp,hk p.1 hp p.2 p.2.property,norm_zero]
  calc
    _ = (↑(√L):ℂ) * ∫ t, ∫ w : Icc a b, F t w := by
      rw [angular_integral]
      simp only [applyKernel,F,integral_const_mul]
    _ = (↑(√L):ℂ) * ∫ w : Icc a b, ∫ t, F t w := by rw [integral_integral_swap hi]
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun w => ?_
      simp only [angular_integral,F,← mul_assoc,integral_mul_const]

theorem kernel_angular_norm (hL : 0 < L) (hc : Continuous (Function.uncurry K))
    (hk : ∀ t ∉ Icc c d, ∀ w ∈ Icc a b, K t w = 0) {J : ℝ → ℝ → ℂ}
    (hJ : ∀ x, ∀ w ∈ Icc a b, angular L (fun t => K t w) x = J x w)
    (u : energy a b) (h₂ : MemLp (applyKernel J u) 2) :
    MemLp (applyKernel K u) 2 ∧ ltwo (applyKernel J u) = √(2*π) * ltwo (applyKernel K u) := by
  obtain ⟨h₁,hs⟩ := kernel_output hc hk u
  have he : angular L (applyKernel K u) = applyKernel J u := by
    funext x
    rw [angular_apply L hc hk u x,applyKernel]
    apply integral_congr_ae
    refine ae_of_all _ fun w => ?_
    simp only [hJ x w w.property]
  rw [← he] at h₂ ⊢
  exact ⟨h₁.memLp_of_hasCompactSupport hs,
    angular_norm hL h₁ (h₁.integrable_of_hasCompactSupport hs)
      (h₁.memLp_of_hasCompactSupport hs) h₂⟩

#print axioms angular_apply
#print axioms kernel_angular_norm
end Flandrin.OpposingTemporal
