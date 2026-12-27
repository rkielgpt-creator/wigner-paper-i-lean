module
public import OpposingWideFubini

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingCutoff.Small
open scoped Real

theorem wide_kernel_measurable {e R : ℝ} (he : 0 < e) (hR : 0 < R)
    (L l c q K : ℝ) (j : ℕ) {χ : ℝ → ℝ} (hχ : Continuous χ) :
    Measurable (fun z : (ℝ × ℝ) × Four × Four =>
      wideKernel e L R l c q K j χ z.2.2 z.2.1 z.1) := by
  have hT := (globalTubeWeight_continuous he (one_div_pos.mpr hR) R j).measurable
  have hM := retained_wide_band_measurable e L R l c q K
  have hG : Measurable (fun z : (ℝ × ℝ) × Four × Four =>
      gaussianKernel (shearB e) (frequency (1/R) z.1.1) z.1.2
        (cartX R z.2.2) (cartY R q z.2.1)) := by
    unfold gaussianKernel exponent coeffA coeffB coeffC squareNorm scalarProd
      uMinus uPlus cartX cartY coord frequency
    fun_prop
  exact (((Complex.measurable_ofReal.comp (hM.comp measurable_fst)).mul
    (Complex.measurable_ofReal.comp (hχ.measurable.comp (by unfold center; fun_prop)))).mul
      (hT.comp measurable_fst)).mul hG

theorem wide_kernel_hs {e L R l c q K a b E D : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (he : 0 < e) (hR : 0 < R) (hl : 0 < l) (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hq : 0 < q) (hK : 0 < K) (hχ : Continuous χ)
    (ha : 0 < a) (hD : 0 ≤ D)
    (hraw : ∀ X Y : Four, ∀ p ∈ retainedQuadrant,
      ‖wideKernel e L R l c q K j χ X Y p‖ ≤ E/q^2 * wideDecay X * wideDecay Y)
    (hpost : ∀ X Y : Four, ‖Y‖ ≤ a ∨ b ≤ ‖Y‖ →
      ‖∫ p in retainedQuadrant, wideKernel e L R l c q K j χ X Y p‖ ≤ D * wideDecay X * wideDecay Y)
    (f g : Space Four) :
    ‖∫ p in retainedQuadrant, ∫ Y, ∫ X, wideTest a b f g (Y,X) *
      wideKernel e L R l c q K j χ X Y p‖ ≤ D*(wideDecayNorm^2 * ‖f‖ * ‖g‖) := by
  let W := (retainedWideBox q K).indicator (fun _ => E/q^2)
  have hQ : MeasurableSet retainedQuadrant :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  have hw : Integrable W volume := by
    have hi : IntegrableOn (fun _ => E/q^2) (retainedWideBox q K) volume :=
      integrableOn_const (isCompact_Icc.prod isCompact_Icc).measure_ne_top
    exact hi.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)
  refine wide_hs ha hD (wideKernel e L R l c q K j χ)
    (wide_kernel_measurable he hR L l c q K j hχ) hw.integrableOn ?_ hpost f g
  filter_upwards [ae_restrict_mem hQ] with p hp
  intro X Y
  unfold W
  by_cases h : p ∈ retainedWideBox q K
  · rw [indicator_of_mem h]
    exact hraw X Y p hp
  have hz : retainedWideBand e L R l c q K p = 0 :=
    by_contra fun hn => h (retained_wide_box hR hl hc hsmall hq hK hp hn).1
  simp [wideKernel,hz,indicator_of_notMem h]

#print axioms wide_kernel_measurable
#print axioms wide_kernel_hs
end Wigner.Opposing.Tube
