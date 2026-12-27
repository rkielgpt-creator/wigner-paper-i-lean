module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic

@[expose] public section

/-! Paper I supplement §4.1, PDF pp. 64–65. Exact damped one-sided step
and the smooth compact frequency cutoff used to justify inverse Fourier
integration. Mathlib's Fourier convention is `exp(-2π i u ξ)`; the
manuscript's angular frequency is `x = 2π ξ`. No Gaussian norm or
Weyl operator premise is discharged in this source-only first module. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Set Filter Complex Real
open scoped Topology SchwartzMap FourierTransform

/-- The literal manuscript half-closed damped step. -/
def dampedStep (a : ℝ) : ℝ → ℂ :=
  (Ici (0 : ℝ)).indicator (fun u : ℝ => Complex.exp (-(a : ℂ)*(u : ℂ)))

def stepDenominator (a ξ : ℝ) : ℂ := (a : ℂ) + ((2*Real.pi*ξ : ℝ) : ℂ)*I

theorem dampedStep_of_nonneg (a : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    dampedStep a u = Complex.exp (-(a : ℂ)*(u : ℂ)) := by
  exact indicator_of_mem hu _

theorem dampedStep_of_neg (a : ℝ) {u : ℝ} (hu : u < 0) : dampedStep a u = 0 := by
  exact indicator_of_notMem (not_le.mpr hu) _

theorem dampedStep_measurable (a : ℝ) : Measurable (dampedStep a) := by
  have h : Continuous (fun u : ℝ => Complex.exp (-(a : ℂ)*(u : ℂ))) := by fun_prop
  exact h.measurable.indicator measurableSet_Ici

theorem dampedStep_norm_le {a : ℝ} (ha : 0 ≤ a) (u : ℝ) : ‖dampedStep a u‖ ≤ 1 := by
  by_cases hu : 0 ≤ u
  · rw [dampedStep_of_nonneg a hu, Complex.norm_exp]
    have he : (-(a : ℂ)*(u : ℂ)).re = -a*u := by simp [Complex.mul_re]
    rw [he, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) hu
  · rw [dampedStep_of_neg a (lt_of_not_ge hu), norm_zero]
    norm_num

theorem dampedStep_integrable {a : ℝ} (ha : 0 < a) : Integrable (dampedStep a) := by
  unfold dampedStep
  rw [integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  exact integrableOn_exp_mul_complex_Ioi (by simpa using (neg_lt_zero.mpr ha)) 0

theorem dampedStep_continuousAt (a : ℝ) {u : ℝ} (hu : u ≠ 0) : ContinuousAt (dampedStep a) u := by
  rcases lt_or_gt_of_ne hu with hun | hup
  · apply continuousAt_const.congr
    filter_upwards [Iio_mem_nhds hun] with v hv
    exact (dampedStep_of_neg a hv).symm
  · have h : Continuous (fun v : ℝ => Complex.exp (-(a : ℂ)*(v : ℂ))) := by fun_prop
    apply h.continuousAt.congr
    filter_upwards [Ioi_mem_nhds hup] with v hv
    exact (dampedStep_of_nonneg a hv.le).symm

theorem stepDenominator_re (a ξ : ℝ) : (stepDenominator a ξ).re = a := by
  simp [stepDenominator, Complex.mul_re]

theorem stepDenominator_ne {a : ℝ} (ha : 0 < a) (ξ : ℝ) : stepDenominator a ξ ≠ 0 := by
  intro h
  have hz := congrArg Complex.re h
  rw [stepDenominator_re, Complex.zero_re] at hz
  exact ha.ne' hz

theorem stepDenominator_inv_norm_le {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    ‖(stepDenominator a ξ)⁻¹‖ ≤ a⁻¹ := by
  rw [norm_inv]
  have hm : a ≤ ‖stepDenominator a ξ‖ := by
    calc
      a = (stepDenominator a ξ).re := (stepDenominator_re a ξ).symm
      _ ≤ ‖stepDenominator a ξ‖ := Complex.re_le_norm _
  simpa only [one_div] using one_div_le_one_div_of_le ha hm

/-- Fourier transform of the exact damped step with Mathlib's 2π convention. -/
theorem dampedStep_fourier {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (dampedStep a) ξ = (stepDenominator a ξ)⁻¹ := by
  rw [Real.fourier_eq']
  simp only [Real.inner_apply, smul_eq_mul]
  have he : (fun u : ℝ => Complex.exp (((-2*Real.pi*(u*ξ) : ℝ) : ℂ)*I)*dampedStep a u) =
      (Ici (0 : ℝ)).indicator (fun u : ℝ => Complex.exp (-stepDenominator a ξ*(u : ℂ))) := by
    funext u
    by_cases hu : 0 ≤ u
    · rw [dampedStep_of_nonneg a hu, indicator_of_mem hu, ← Complex.exp_add]
      congr 1
      unfold stepDenominator
      push_cast
      ring
    · rw [dampedStep_of_neg a (lt_of_not_ge hu), indicator_of_notMem hu, mul_zero]
  rw [he, integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hn : (-stepDenominator a ξ).re < 0 := by
    rw [Complex.neg_re, stepDenominator_re]
    exact neg_lt_zero.mpr ha
  rw [integral_exp_mul_complex_Ioi hn]
  simp [one_div]

/-- A fixed smooth compactly supported cutoff with inner radius 1 and
outer radius 2; it is one at zero and bounded by one everywhere. -/
def inverseBump : ContDiffBump (0 : ℝ) := ⟨1,2,by norm_num,by norm_num⟩

def inverseCutoff : 𝓢(ℝ, ℂ) := by
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ inverseBump) :=
    inverseBump.hasCompactSupport.comp_left rfl
  exact hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp inverseBump.contDiff)

theorem inverseCutoff_zero : inverseCutoff 0 = 1 := by
  change ((inverseBump 0 : ℝ) : ℂ) = 1
  rw [inverseBump.one_of_mem_closedBall (by simp [inverseBump])]
  norm_num

theorem inverseCutoff_compact : HasCompactSupport inverseCutoff := by
  exact inverseBump.hasCompactSupport.comp_left (g := Complex.ofRealCLM) rfl

theorem inverseCutoff_norm_le (ξ : ℝ) : ‖inverseCutoff ξ‖ ≤ 1 := by
  change ‖(inverseBump ξ : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg inverseBump.nonneg]
  exact inverseBump.le_one

def inverseCutoffKernel : 𝓢(ℝ, ℂ) := 𝓕⁻ inverseCutoff

theorem inverseCutoffKernel_mass : (∫ v : ℝ, inverseCutoffKernel v) = 1 := by
  have he : (𝓕 inverseCutoffKernel : 𝓢(ℝ,ℂ)) = inverseCutoff :=
    FourierTransform.fourier_fourierInv_eq (F:=𝓢(ℝ,ℂ)) inverseCutoff
  have h := congrArg (fun f : 𝓢(ℝ, ℂ) => f 0) he
  change (𝓕 inverseCutoffKernel : 𝓢(ℝ,ℂ)) 0 = inverseCutoff 0 at h
  rw [SchwartzMap.fourier_coe,Real.fourier_eq',inverseCutoff_zero] at h
  simpa [Real.inner_apply] using h

/-- This is the convolution expression for the inverse transform with
frequency cutoff `inverseCutoff (ξ/L)`, after changing variables in
the inverse kernel.  The frequency identity is proved separately. -/
def stepConvolved (a L u : ℝ) : ℂ :=
  ∫ v : ℝ, inverseCutoffKernel v * dampedStep a (u-L⁻¹*v)

theorem stepConvolved_norm_le {a : ℝ} (ha : 0 ≤ a) (L u : ℝ) :
    ‖stepConvolved a L u‖ ≤ ∫ v : ℝ, ‖inverseCutoffKernel v‖ := by
  unfold stepConvolved
  apply norm_integral_le_of_norm_le inverseCutoffKernel.integrable.norm
  exact ae_of_all _ fun v => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg (inverseCutoffKernel v)) (dampedStep_norm_le ha _)

theorem stepConvolved_tendsto {a u : ℝ} (ha : 0 ≤ a) (hu : u ≠ 0) :
    Tendsto (fun L : ℝ => stepConvolved a L u) atTop (𝓝 (dampedStep a u)) := by
  let F (L v : ℝ) := inverseCutoffKernel v * dampedStep a (u-L⁻¹*v)
  have hm (L : ℝ) : AEStronglyMeasurable (F L) := by
    have hc : Continuous (fun v : ℝ => u-L⁻¹*v) := by fun_prop
    exact (inverseCutoffKernel.continuous.measurable.mul
      ((dampedStep_measurable a).comp hc.measurable)).aestronglyMeasurable
  have hb (L : ℝ) : ∀ᵐ v ∂volume, ‖F L v‖ ≤ ‖inverseCutoffKernel v‖ :=
    ae_of_all _ fun v => by
      change ‖inverseCutoffKernel v * dampedStep a (u-L⁻¹*v)‖ ≤ _
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg (inverseCutoffKernel v)) (dampedStep_norm_le ha _)
  have ht (v : ℝ) : Tendsto (fun L : ℝ => u-L⁻¹*v) atTop (𝓝 u) := by
    simpa using (tendsto_const_nhds (x:=u)).sub
      ((tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).mul_const v)
  have hlim : ∀ᵐ v ∂volume, Tendsto (fun L : ℝ => F L v) atTop
      (𝓝 (inverseCutoffKernel v * dampedStep a u)) :=
    ae_of_all _ fun v => tendsto_const_nhds.mul ((dampedStep_continuousAt a hu).tendsto.comp (ht v))
  have h := tendsto_integral_filter_of_dominated_convergence
    (fun v : ℝ => ‖inverseCutoffKernel v‖) (Eventually.of_forall hm)
      (Eventually.of_forall hb) inverseCutoffKernel.integrable.norm hlim
  rw [integral_mul_const, inverseCutoffKernel_mass, one_mul] at h
  exact h

#print axioms dampedStep_fourier
#print axioms dampedStep_integrable
#print axioms inverseCutoff_compact
#print axioms inverseCutoffKernel_mass
#print axioms stepConvolved_norm_le
#print axioms stepConvolved_tendsto
end Flandrin.InverseCutoff
