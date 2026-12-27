module
public import ProbeSchwartz
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
public import Mathlib.Analysis.Fourier.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! Lemma 3.4. Convergence of Gaussian smoothing in the Schwartz topology.
Fourier transformation turns the convolution into multiplication by a
rescaled Schwartz function equal to one at the origin. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set Filter Topology FourierTransform
open scoped SchwartzMap Convolution

/-- Probability density with standard deviation σ, for σ positive. -/
def smoothingKernel (σ : ℝ) : 𝓢(ℝ,ℂ) :=
  if hσ : 0 < σ then
    ((↑((√(2*π)*σ)⁻¹) : ℂ)) •
      Flandrin.packetSchwartz (1/(2*σ^2)) (by positivity) 0 0
  else 0

theorem smoothingKernel_apply {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    smoothingKernel σ t =
    ((↑((√(2*π)*σ)⁻¹) : ℂ)) * (exp (-(1/(2*σ^2))*t^2) : ℂ) := by
  rw [smoothingKernel,dite_eq_left hσ,smul_apply,smul_eq_mul]
  change _ * Flandrin.packetGaussian _ _ _ _ = _
  rw [Flandrin.packetGaussian,zero_mul,add_zero,add_zero,Complex.ofReal_exp]
  push_cast
  rfl

theorem smoothingKernel_mass : ∫ t : ℝ, smoothingKernel 1 t = 1 := by
  simp_rw [smoothingKernel_apply one_pos]
  rw [integral_const_mul,integral_complex_ofReal,integral_gaussian,
    show π/(1/(2*(1:ℝ)^2)) = 2*π by ring,mul_one,← Complex.ofReal_mul,
    inv_mul_cancel₀ (by positivity),Complex.ofReal_one]

theorem smoothingKernel_dilate {σ : ℝ} (hσ : 0 < σ) (t : ℝ) :
    smoothingKernel σ (σ*t) = (σ:ℂ)⁻¹ * smoothingKernel 1 t := by
  rw [smoothingKernel_apply hσ,smoothingKernel_apply one_pos,
    show -(1/(2*σ^2))*(σ*t)^2 = -(1/(2*1^2))*t^2 by field_simp]
  push_cast
  ring

theorem smoothingKernel_fourier_zero : 𝓕 (smoothingKernel 1) 0 = 1 := by
  rw [SchwartzMap.fourier_coe,Real.fourier_real_eq_integral_exp_smul]
  simpa using smoothingKernel_mass

theorem smoothingKernel_fourier {σ : ℝ} (hσ : 0 < σ) (ξ : ℝ) :
    𝓕 (smoothingKernel σ) ξ = 𝓕 (smoothingKernel 1) (σ • ξ) := by
  rw [SchwartzMap.fourier_coe,SchwartzMap.fourier_coe,
    Real.fourier_real_eq_integral_exp_smul,Real.fourier_real_eq_integral_exp_smul]
  let F := fun t : ℝ => Complex.exp (↑(-2 * π * t * ξ) * Complex.I) • smoothingKernel σ t
  have hchange := Measure.integral_comp_mul_left F σ
  rw [abs_of_pos (inv_pos.mpr hσ),Complex.real_smul,Complex.ofReal_inv] at hchange
  apply mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hσ.ne'))
  refine hchange.symm.trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  unfold F
  rw [smoothingKernel_dilate hσ,smul_eq_mul,smul_eq_mul,smul_eq_mul,
      show -2*π*(σ*t)*ξ = -2*π*t*(σ*ξ) by ring,mul_left_comm]

/-- Gaussian smoothing is a Schwartz function at every positive width. -/
def smoothCarrier (σ : ℝ) (e : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.convolution (ContinuousLinearMap.mul ℂ ℂ) e (smoothingKernel σ)

theorem smoothCarrier_apply (σ : ℝ) (e : 𝓢(ℝ,ℂ)) (x : ℝ) :
    smoothCarrier σ e x = ∫ y : ℝ, e y * smoothingKernel σ (x-y) := by
  rw [smoothCarrier,SchwartzMap.convolution_apply]
  rfl

theorem smoothCarrier_fourier {σ : ℝ} (hσ : 0 < σ) (e : 𝓢(ℝ,ℂ)) :
    𝓕 (smoothCarrier σ e) =
      SchwartzMap.smulLeftCLM ℂ (fun ξ => 𝓕 (smoothingKernel 1) (σ • ξ)) (𝓕 e) := by
  rw [smoothCarrier,SchwartzMap.fourier_convolution]
  ext ξ
  rw [SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),SchwartzMap.pairing_apply_apply,
    smoothingKernel_fourier hσ,smul_eq_mul]
  exact mul_comm _ _

theorem tendsto_smoothCarrier (e : 𝓢(ℝ,ℂ)) :
    Tendsto (fun σ : ℝ => smoothCarrier σ e) (𝓝[>] 0) (𝓝 e) := by
  have h := (SchwartzMap.tendsto_smulLeftCLM_comp_smul (𝓕 e)
    smoothingKernel_fourier_zero).mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have ht := (continuous_fourierInv.tendsto (𝓕 e)).comp h
  rw [fourierInv_fourier_eq] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  rw [Function.comp_apply,← smoothCarrier_fourier (show 0 < σ from hσ),
    fourierInv_fourier_eq]

#print axioms smoothingKernel_mass
#print axioms smoothCarrier_apply
#print axioms tendsto_smoothCarrier
end Wigner.NegativeCorrection
