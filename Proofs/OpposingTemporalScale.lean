module
public import OpposingTemporalPlancherel

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Angular output transform with factor √L.
This is √(2π) times the unitary normalization in the text. All output
bounds for this transform therefore pass to the original operator.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real FourierTransform Set
open Flandrin.OpposingCutoff
open scoped SchwartzMap InnerProductSpace ComplexConjugate

def angular (L : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ := (↑(√L):ℂ) * 𝓕 f (L/(2*π)*x)

variable {L : ℝ} {f : ℝ → ℂ}

theorem angular_integral (L : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    angular L f x = (↑(√L):ℂ) * ∫ t, wave (-L*x*t) * f t := by
  rw [angular,Real.fourier_eq']
  congr 1
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  simp only [Real.inner_apply,smul_eq_mul,wave]
  rw [show -2*π*(t*(L/(2*π)*x)) = -L*x*t by field_simp]

theorem unscale (hL : 0 < L) (hc : Continuous f) (ha : MemLp (angular L f) 2) :
    MemLp (𝓕 f) 2 := by
  let r := L / (2*π)
  have hr : 0 < r := by unfold r; positivity
  have hm : AEStronglyMeasurable (𝓕 f) volume := by
    have hg : Continuous (fun p : ℝ × ℝ => wave (-2*π*(p.2*p.1)) * f p.2) :=
      (wave_continuous.comp (by fun_prop)).mul (hc.comp continuous_snd)
    have he : 𝓕 f = fun w => ∫ t, wave (-2*π*(t*w)) * f t := by
      ext w
      rw [Real.fourier_eq']
      simp only [Real.inner_apply,smul_eq_mul,wave]
    rw [he]
    exact hg.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq_norm hm).mpr
  have hi := (memLp_two_iff_integrable_sq_norm ha.aestronglyMeasurable).mp ha
  refine ((hi.comp_mul_left' (inv_ne_zero hr.ne')).const_mul L⁻¹).congr ?_
  refine ae_of_all _ fun x => ?_
  change L⁻¹ * ‖(↑(√L):ℂ) * 𝓕 f (r*(r⁻¹*x))‖^2 = _
  rw [mul_inv_cancel_left₀ hr.ne',norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg L),
    mul_pow,Real.sq_sqrt hL.le,inv_mul_cancel_left₀ hL.ne']

theorem angular_norm (hL : 0 < L) (hc : Continuous f) (hf : Integrable f) (h₂ : MemLp f 2)
    (ha : MemLp (angular L f) 2) : ltwo (angular L f) = √(2*π) * ltwo f := by
  have he := ltwo_fourier hf h₂ (unscale hL hc ha)
  rw [← he]
  apply (sq_eq_sq₀ (ltwo_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (ltwo_nonneg _))).mp
  rw [ltwo_sq,mul_pow,Real.sq_sqrt (by positivity),ltwo_sq]
  simp only [angular,norm_mul,Complex.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hL.le,integral_const_mul]
  rw [Measure.integral_comp_mul_left (fun y => ‖𝓕 f y‖^2) (L/(2*π)),
    abs_of_pos (by positivity),smul_eq_mul]
  field_simp

#print axioms angular_integral
#print axioms angular_norm
end Flandrin.OpposingTemporal
