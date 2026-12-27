module
public import PaperOneTrapassoTruncatedMultiplier
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Actual fixed-cut Hilbert L² test-pair estimate

Independent Fourier/Plancherel argument for the literal kernel
1/(2π i t) on ε < |t| < H. The uniform scalar Fourier bound is the
already native-verified physical multiplier theorem. This module
proves the fixed-cut estimate for Schwartz test functions; extension
to the cut-off L² functions and true short graph kernels requires the
separate bounded kernel continuity/localization proof. No variable
maximal Hilbert transform is asserted.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Complex Set MeasureTheory FourierTransform
open scoped FourierTransform Convolution SchwartzMap ComplexConjugate ENNReal
attribute [local instance] Classical.propDecidable

def fixedHilbertSupportDot (ε H : ℝ) : Set ℝ :=
  {t : ℝ | ε < |t| ∧ |t| < H}

def fixedHilbertKernelDot (ε H : ℝ) : ℝ→ℂ :=
  (fixedHilbertSupportDot ε H).indicator
    (fun t : ℝ => 1/(2*(Real.pi:ℂ)*Complex.I*(t:ℂ)))

theorem fixedHilbertSupport_measurable_dot (ε H : ℝ) :
    MeasurableSet (fixedHilbertSupportDot ε H) :=
  (measurableSet_lt measurable_const (continuous_id.abs : Continuous (fun t : ℝ => |t|)).measurable).inter
    (measurableSet_lt (continuous_id.abs : Continuous (fun t : ℝ => |t|)).measurable measurable_const)

/-- Actual finite-cut kernel is integrable, even though its L¹
bound is not uniform in the endpoints. -/
theorem fixedHilbertKernel_integrable_dot {ε H : ℝ} (hε : 0<ε) :
    Integrable (fixedHilbertKernelDot ε H) := by
  let S := fixedHilbertSupportDot ε H
  let C : ℝ := 1/(2*Real.pi*ε)
  have hS : MeasurableSet S := fixedHilbertSupport_measurable_dot ε H
  have hfinite : (volume : Measure ℝ) S ≠ ∞ := by
    have hsub : S⊆Ioo (-H) H := fun t ht => abs_lt.mp ht.2
    exact (lt_of_le_of_lt (measure_mono hsub) (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne
  have hMajor : Integrable (S.indicator (fun _t : ℝ => C)) :=
    (integrable_indicator_iff hS).2 (integrableOn_const hfinite)
  have hMeas : Measurable (fixedHilbertKernelDot ε H) := by
    unfold fixedHilbertKernelDot
    apply Measurable.indicator _ hS
    fun_prop
  apply hMajor.mono' hMeas.aestronglyMeasurable
  filter_upwards with t
  by_cases ht : t∈S
  · have htε : ε < |t| := ht.1
    have hden : ‖2*(Real.pi:ℂ)*Complex.I*(t:ℂ)‖=2*Real.pi*|t| := by
      simp [Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    change ‖S.indicator _ t‖ ≤ S.indicator _ t
    rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,norm_div,norm_one,hden]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (mul_le_mul_of_nonneg_left htε.le (by positivity))
  · change ‖S.indicator _ t‖ ≤ S.indicator _ t
    simp only [Set.indicator_of_notMem ht,norm_zero,le_refl]

/-- The actual Mathlib 2π Fourier transform agrees with the
physical multiplier at momentum 2πξ. -/
theorem fixedHilbertKernel_fourier_dot {ε H : ℝ} (hε : 0<ε) (hEH : ε≤H) (ξ : ℝ) :
    𝓕 (fixedHilbertKernelDot ε H) ξ =
      physicalTruncatedHilbertMultiplierDot ε H (2*Real.pi*ξ) := by
  let S := fixedHilbertSupportDot ε H
  have hS : MeasurableSet S := fixedHilbertSupport_measurable_dot ε H
  rw [Real.fourier_real_eq_integral_exp_smul,
    ← physicalTruncatedHilbertMultiplier_integral_dot (2*Real.pi*ξ) hε hEH]
  change _ = ∫ t in S, Complex.exp (((-((2*Real.pi*ξ)*t):ℝ):ℂ)*Complex.I)/
    (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))
  rw [← integral_indicator hS]
  apply integral_congr_ae
  filter_upwards with t
  change Complex.exp ((↑(-2*Real.pi*t*ξ))*Complex.I) *
    S.indicator (fun t : ℝ => 1/(2*(Real.pi:ℂ)*Complex.I*(t:ℂ))) t =
    S.indicator (fun t : ℝ =>
      Complex.exp (((-((2*Real.pi*ξ)*t):ℝ):ℂ)*Complex.I)/
        (2*(Real.pi:ℂ)*Complex.I*(t:ℂ))) t
  have hPhase : -2*Real.pi*t*ξ = -((2*Real.pi*ξ)*t) := by ring
  rw [hPhase]
  by_cases ht : t∈S
  · rw [Set.indicator_of_mem ht,Set.indicator_of_mem ht,mul_one_div]
  · simp only [Set.indicator_of_notMem ht,mul_zero]

theorem fixedHilbertKernel_fourier_norm_le_dot {ε H : ℝ} (hε : 0<ε) (hEH : ε≤H) (ξ : ℝ) :
    ‖𝓕 (fixedHilbertKernelDot ε H) ξ‖≤6/Real.pi := by
  rw [fixedHilbertKernel_fourier_dot hε hEH]
  exact physicalTruncatedHilbertMultiplier_norm_le_dot _ hε hEH

/-- Schwartz Cauchy-Schwarz with exactly the actual L² norms of the
same realized functions. -/
theorem short_schwartz_norm_product_dot (u v : 𝓢(ℝ,ℂ)) :
    (∫ x,‖v x‖*‖u x‖) ≤ ‖v.toLp 2 (volume : Measure ℝ)‖*‖u.toLp 2 (volume : Measure ℝ)‖ := by
  have hv : MemLp (v:ℝ→ℂ) (ENNReal.ofReal (2:ℝ)) volume := by
    simpa using v.memLp 2 two_ne_zero volume
  have hu : MemLp (u:ℝ→ℂ) (ENNReal.ofReal (2:ℝ)) volume := by
    simpa using u.memLp 2 two_ne_zero volume
  have hc := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hv hu
  have hvn : ‖v.toLp 2 (volume : Measure ℝ)‖ =
      (∫ x,‖v x‖^(2:ℝ))^(1/(2:ℝ)) := by
    simpa [one_div] using
      (SchwartzMap.norm_toLp' (f:=v) (p:=2) (μ:=(volume : Measure ℝ)) two_ne_zero ENNReal.ofNat_ne_top)
  have hun : ‖u.toLp 2 (volume : Measure ℝ)‖ =
      (∫ x,‖u x‖^(2:ℝ))^(1/(2:ℝ)) := by
    simpa [one_div] using
      (SchwartzMap.norm_toLp' (f:=u) (p:=2) (μ:=(volume : Measure ℝ)) two_ne_zero ENNReal.ofNat_ne_top)
  rw [← hvn,← hun] at hc
  exact hc

/-- Literal convolution pairing; the Hilbert scalar kernel is not
identified with an unrelated bounded operator. -/
def fixedHilbertPairDot (ε H : ℝ) (u v : ℝ→ℂ) : ℂ :=
  ∫ x, inner ℂ (v x) ((fixedHilbertKernelDot ε H ⋆[ContinuousLinearMap.mul ℂ ℂ] u) x)

theorem fixedHilbertPair_literal_dot (ε H : ℝ) (u v : ℝ→ℂ) :
    fixedHilbertPairDot ε H u v =
      ∫ x, conj (v x)*(∫ t, fixedHilbertKernelDot ε H t*u (x-t)) := by
  simp only [fixedHilbertPairDot,RCLike.inner_apply',MeasureTheory.convolution,ContinuousLinearMap.mul_apply']

/-- Genuinely bounded fixed-cut physical Hilbert convolution on
Schwartz test pairings, independent of ε and H. This uses the actual
integrable kernel, Fourier convolution theorem and a sesquilinear
Fourier Fubini identity (no assumed convolution Plancherel theorem). -/
theorem fixedHilbertPair_schwartz_bound_dot {ε H : ℝ} (hε : 0<ε) (hEH : ε≤H)
    (u v : 𝓢(ℝ,ℂ)) :
    ‖fixedHilbertPairDot ε H u v‖ ≤
      (6/Real.pi)*(‖v.toLp 2 (volume : Measure ℝ)‖*‖u.toLp 2 (volume : Measure ℝ)‖) := by
  let k := fixedHilbertKernelDot ε H
  let q : ℝ→ℂ := k ⋆[ContinuousLinearMap.mul ℂ ℂ] (u:ℝ→ℂ)
  let V : 𝓢(ℝ,ℂ) := 𝓕⁻ v
  let U : 𝓢(ℝ,ℂ) := 𝓕⁻ u
  let C : ℝ := 6/Real.pi
  have hk : Integrable k := fixedHilbertKernel_integrable_dot hε
  have hq : Integrable q :=
    hk.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) u.integrable
  have hSwap :
      (∫ x, inner ℂ ((𝓕 V) x) (q x)) =
        ∫ ξ, inner ℂ (V ξ) (𝓕⁻ q ξ) := by
    simpa [innerSL_apply_apply] using! VectorFourier.integral_sesq_fourierIntegral_eq_neg_flip
      (innerSL ℂ) (L:=innerₗ ℝ) (μ:=(volume : Measure ℝ)) (ν:=(volume : Measure ℝ))
      Real.continuous_fourierChar continuous_inner V.integrable hq
  have hFV : 𝓕 V=v := FourierTransform.fourier_fourierInv_eq v
  rw [hFV] at hSwap
  have hQ (ξ : ℝ) : 𝓕⁻ q ξ = (𝓕 k (-ξ))*(U ξ) := by
    rw [Real.fourierInv_eq_fourier_neg]
    change 𝓕 (k ⋆[ContinuousLinearMap.mul ℂ ℂ] (u:ℝ→ℂ)) (-ξ) = _
    rw [Real.fourier_mul_convolution_eq hk u.integrable]
    congr 1
  have hpoint (ξ : ℝ) : ‖inner ℂ (V ξ) (𝓕⁻ q ξ)‖≤C*(‖V ξ‖*‖U ξ‖) := by
    rw [hQ]
    calc
      _ ≤ ‖V ξ‖*‖(𝓕 k (-ξ))*(U ξ)‖ := norm_inner_le_norm _ _
      _ = ‖𝓕 k (-ξ)‖*(‖V ξ‖*‖U ξ‖) := by rw [norm_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (fixedHilbertKernel_fourier_norm_le_dot hε hEH (-ξ))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hUV : Integrable (fun ξ => ‖V ξ‖*‖U ξ‖) := by
    exact ((V.memLp 2 two_ne_zero volume).norm).integrable_mul
      ((U.memLp 2 two_ne_zero volume).norm)
  have hvn : ‖V.toLp 2 (volume : Measure ℝ)‖=‖v.toLp 2 (volume : Measure ℝ)‖ :=
    SchwartzMap.norm_fourierInv_toL2_eq v
  have hun : ‖U.toLp 2 (volume : Measure ℝ)‖=‖u.toLp 2 (volume : Measure ℝ)‖ :=
    SchwartzMap.norm_fourierInv_toL2_eq u
  change ‖∫ x, inner ℂ (v x) (q x)‖ ≤ _
  rw [hSwap]
  calc
    _ ≤ ∫ ξ, ‖inner ℂ (V ξ) (𝓕⁻ q ξ)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ ξ, C*(‖V ξ‖*‖U ξ‖) :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (hUV.const_mul _) (Filter.Eventually.of_forall hpoint)
    _ = C*(∫ ξ, ‖V ξ‖*‖U ξ‖) := integral_const_mul _ _
    _ ≤ C*(‖V.toLp 2 (volume : Measure ℝ)‖*‖U.toLp 2 (volume : Measure ℝ)‖) :=
      mul_le_mul_of_nonneg_left (short_schwartz_norm_product_dot U V) (by dsimp [C]; positivity)
    _ = _ := by rw [hvn,hun]

#print axioms fixedHilbertSupport_measurable_dot
#print axioms fixedHilbertKernel_integrable_dot
#print axioms fixedHilbertKernel_fourier_dot
#print axioms fixedHilbertKernel_fourier_norm_le_dot
#print axioms short_schwartz_norm_product_dot
#print axioms fixedHilbertPair_literal_dot
#print axioms fixedHilbertPair_schwartz_bound_dot
end Wigner.PaperOneTrapasso
