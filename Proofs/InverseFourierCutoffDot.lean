module
public import InverseDampedStepDot
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

/-! Literal smooth compact frequency cutoff for the damped inverse step,
Paper I supplement §4.1. Fubini uses the product of two genuine L¹
functions. The inverse-transform kernel is rescaled by the exact
Jacobian; no pointwise inversion at the jump is asserted. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Set Filter Complex Real
open scoped Topology SchwartzMap FourierTransform

def plusPhase (ξ u : ℝ) : ℂ := Complex.exp (((2*Real.pi*(ξ*u) : ℝ) : ℂ)*I)

@[simp] theorem plusPhase_norm (ξ u : ℝ) : ‖plusPhase ξ u‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

theorem plusPhase_sub (ξ u v : ℝ) :
    plusPhase ξ (u-v) = plusPhase ξ u * plusPhase ξ (-v) := by
  unfold plusPhase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem dampedStep_inverse_freq {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    (stepDenominator a ξ)⁻¹ = ∫ v : ℝ, plusPhase ξ (-v)*dampedStep a v := by
  rw [← dampedStep_fourier ha ξ, Real.fourier_eq']
  simp only [Real.inner_apply,smul_eq_mul]
  apply integral_congr_ae
  exact ae_of_all _ fun v => by
    congr 1
    unfold plusPhase
    congr 1
    push_cast
    ring

theorem scaledCutoff_integrable {L : ℝ} (hL : L ≠ 0) :
    Integrable (fun ξ : ℝ => inverseCutoff (L⁻¹*ξ)) :=
  inverseCutoff.integrable.comp_mul_left' (inv_ne_zero hL)

theorem inverseCutoff_scaled_tendsto (ξ : ℝ) :
    Tendsto (fun L : ℝ => inverseCutoff (L⁻¹*ξ)) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => L⁻¹*ξ) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero : Tendsto (fun L : ℝ => L⁻¹) atTop (𝓝 0)).mul_const ξ
  have ht := inverseCutoff.continuous.continuousAt.tendsto.comp h
  have he : ((inverseCutoff : ℝ → ℂ) ∘ fun L : ℝ => L⁻¹*ξ) =
      (fun L : ℝ => inverseCutoff (L⁻¹*ξ)) := by
    funext L
    exact Function.comp_apply
  rw [he,inverseCutoff_zero] at ht
  exact ht

theorem inverseCutoffKernel_formula (u : ℝ) :
    inverseCutoffKernel u = ∫ ξ : ℝ, plusPhase ξ u * inverseCutoff ξ := by
  change (𝓕⁻ inverseCutoff : 𝓢(ℝ,ℂ)) u = _
  simp only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', Real.inner_apply, smul_eq_mul, plusPhase]

/-- Exact inverse Fourier dilation, not an asymptotic identity. -/
theorem inverseCutoff_rescale {L : ℝ} (hL : 0 < L) (q : ℝ) :
    (∫ ξ : ℝ, plusPhase ξ q * inverseCutoff (L⁻¹*ξ)) =
      (L : ℂ)*inverseCutoffKernel (L*q) := by
  calc
    _ = ∫ ξ : ℝ, (fun v : ℝ => plusPhase v (L*q)*inverseCutoff v) (L⁻¹*ξ) := by
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        congr 1
        unfold plusPhase
        congr 1
        push_cast
        field_simp [hL.ne']
        <;> ring
    _ = |(L⁻¹)⁻¹| • (∫ v : ℝ, plusPhase v (L*q)*inverseCutoff v) :=
      Measure.integral_comp_mul_left (fun v : ℝ => plusPhase v (L*q)*inverseCutoff v) L⁻¹
    _ = _ := by
      rw [inv_inv, abs_of_pos hL, ← inverseCutoffKernel_formula, Complex.real_smul]

/-- Actual frequency-cut inverse transform; compact cutoff is dilated
at scale L, and retains both the Cauchy denominator and its phase. -/
def freqCutStep (a L u : ℝ) : ℂ :=
  ∫ ξ : ℝ, plusPhase ξ u * inverseCutoff (L⁻¹*ξ) * (stepDenominator a ξ)⁻¹

theorem freqCutStep_integrable {a L : ℝ} (ha : 0 < a) (hL : L ≠ 0) (u : ℝ) :
    Integrable (fun ξ : ℝ => plusPhase ξ u * inverseCutoff (L⁻¹*ξ) * (stepDenominator a ξ)⁻¹) := by
  have hc : Continuous (fun ξ : ℝ => plusPhase ξ u * inverseCutoff (L⁻¹*ξ)) := by
    unfold plusPhase
    fun_prop
  have hd : Continuous (fun ξ : ℝ => stepDenominator a ξ) := by unfold stepDenominator; fun_prop
  have hi : Continuous (fun ξ : ℝ => (stepDenominator a ξ)⁻¹) := hd.inv₀ (stepDenominator_ne ha)
  refine ((scaledCutoff_integrable hL).norm.mul_const a⁻¹).mono'
    ((hc.mul hi).aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, norm_mul, plusPhase_norm, one_mul]
  exact mul_le_mul_of_nonneg_left (stepDenominator_inv_norm_le ha ξ) (norm_nonneg _)

theorem freqCutStep_continuous {a L : ℝ} (ha : 0 < a) (hL : L ≠ 0) :
    Continuous (freqCutStep a L) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  let F (v ξ : ℝ) := plusPhase ξ v * inverseCutoff (L⁻¹*ξ) * (stepDenominator a ξ)⁻¹
  have hm : ∀ᶠ v in 𝓝 u, AEStronglyMeasurable (F v) :=
    Eventually.of_forall fun v => (freqCutStep_integrable ha hL v).aestronglyMeasurable
  have hb : ∀ᶠ v in 𝓝 u, ∀ᵐ ξ ∂volume, ‖F v ξ‖ ≤ ‖inverseCutoff (L⁻¹*ξ)‖ * a⁻¹ :=
    Eventually.of_forall fun v => ae_of_all _ fun ξ => by
      change ‖plusPhase ξ v * inverseCutoff (L⁻¹*ξ) * (stepDenominator a ξ)⁻¹‖ ≤ _
      simp only [norm_mul, plusPhase_norm, one_mul]
      exact mul_le_mul_of_nonneg_left (stepDenominator_inv_norm_le ha ξ) (norm_nonneg _)
  have hl : ∀ᵐ ξ ∂volume, Tendsto (fun v => F v ξ) (𝓝 u) (𝓝 (F u ξ)) :=
    ae_of_all _ fun ξ => by
      have hc : Continuous (fun v : ℝ => F v ξ) := by unfold F plusPhase; fun_prop
      exact hc.continuousAt.tendsto
  exact tendsto_integral_filter_of_dominated_convergence
    (fun ξ : ℝ => ‖inverseCutoff (L⁻¹*ξ)‖ * a⁻¹) hm hb
    ((scaledCutoff_integrable hL).norm.mul_const a⁻¹) hl

theorem inverseConvolutionRescale {a L u : ℝ} (hL : 0 < L) :
    (∫ y : ℝ, ((L : ℂ)*inverseCutoffKernel (L*(u-y)))*dampedStep a y) = stepConvolved a L u := by
  let g (v : ℝ) := inverseCutoffKernel v * dampedStep a (u-L⁻¹*v)
  have he (y : ℝ) : u-L⁻¹*(L*(u-y)) = y := by
    field_simp [hL.ne']
    <;> ring
  calc
    _ = (L : ℂ) * ∫ y : ℝ, g (L*(u-y)) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun y => by simp only [g, he y, mul_assoc]
    _ = (L : ℂ) * ∫ v : ℝ, g (L*v) := by
      rw [integral_sub_left_eq_self (fun v : ℝ => g (L*v)) volume u]
    _ = (L : ℂ) * (|L⁻¹| • ∫ v : ℝ, g v) := by
      rw [Measure.integral_comp_mul_left g L]
    _ = stepConvolved a L u := by
      rw [abs_of_pos (inv_pos.mpr hL), Complex.real_smul, Complex.ofReal_inv,
        ← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hL.ne'), one_mul]
      rfl

/-- The central inverse-cutoff identity. Both sides are total Bochner
integrals; actual absolute integrability on the frequency side and the
joint (frequency, step-position) product is proved, not assumed. -/
theorem freqCutStep_eq_convolved {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (u : ℝ) :
    freqCutStep a L u = stepConvolved a L u := by
  let F (ξ y : ℝ) := plusPhase ξ (u-y) * inverseCutoff (L⁻¹*ξ) * dampedStep a y
  have hFcont : Continuous (fun p : ℝ × ℝ => plusPhase p.1 (u-p.2)*inverseCutoff (L⁻¹*p.1)) := by
    unfold plusPhase
    fun_prop
  have hFmeas : AEStronglyMeasurable (Function.uncurry F) (volume.prod volume) :=
    (hFcont.measurable.mul ((dampedStep_measurable a).comp measurable_snd)).aestronglyMeasurable
  have hF : Integrable (Function.uncurry F) (volume.prod volume) := by
    refine ((scaledCutoff_integrable hL.ne').norm.mul_prod (dampedStep_integrable ha).norm).mono'
      hFmeas (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, F, norm_mul, plusPhase_norm, one_mul]
    exact le_rfl
  calc
    freqCutStep a L u = ∫ ξ : ℝ, ∫ y : ℝ, F ξ y := by
      unfold freqCutStep
      apply integral_congr_ae
      exact ae_of_all _ fun ξ => by
        change plusPhase ξ u * inverseCutoff (L⁻¹*ξ) * (stepDenominator a ξ)⁻¹ = ∫ y : ℝ, F ξ y
        rw [dampedStep_inverse_freq ha ξ, ← integral_const_mul]
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          rw [show F ξ y = plusPhase ξ (u-y) * inverseCutoff (L⁻¹*ξ) * dampedStep a y from rfl,
            plusPhase_sub]
          ring
    _ = ∫ y : ℝ, ∫ ξ : ℝ, F ξ y := integral_integral_swap hF
    _ = ∫ y : ℝ, ((L : ℂ)*inverseCutoffKernel (L*(u-y)))*dampedStep a y := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => by
        simp only [F, integral_mul_const]
        rw [inverseCutoff_rescale hL]
    _ = stepConvolved a L u := inverseConvolutionRescale hL

theorem freqCutStep_norm_le {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (u : ℝ) :
    ‖freqCutStep a L u‖ ≤ ∫ v : ℝ, ‖inverseCutoffKernel v‖ := by
  rw [freqCutStep_eq_convolved ha hL]
  exact stepConvolved_norm_le ha.le L u

theorem freqCutStep_tendsto {a u : ℝ} (ha : 0 < a) (hu : u ≠ 0) :
    Tendsto (fun L : ℝ => freqCutStep a L u) atTop (𝓝 (dampedStep a u)) := by
  refine (stepConvolved_tendsto ha.le hu).congr' ?_
  filter_upwards [Ioi_mem_atTop 0] with L hL
  exact (freqCutStep_eq_convolved ha hL u).symm

#print axioms inverseCutoff_rescale
#print axioms freqCutStep_integrable
#print axioms inverseConvolutionRescale
#print axioms freqCutStep_eq_convolved
#print axioms freqCutStep_norm_le
#print axioms freqCutStep_tendsto
end Flandrin.InverseCutoff
