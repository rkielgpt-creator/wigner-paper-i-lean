module
public import WignerCovariance

@[expose] public section

/-! Exact position marginal of the physical Wigner integral on Schwartz waves. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped ComplexConjugate SchwartzMap

def correlation (f g : ℝ → ℂ) (q y : ℝ) := f (q+y) * conj (g (q-y))

def schwartzSlice (f g : 𝓢(ℝ, ℂ)) (q : ℝ) : 𝓢(ℝ, ℂ) :=
  let u := SchwartzMap.compCLMOfAntilipschitz ℂ
    ((Function.HasTemperateGrowth.const q).add Function.HasTemperateGrowth.id')
    (isometry_add_left q).antilipschitzWith f
  let v := SchwartzMap.compCLMOfAntilipschitz ℂ
    ((Function.HasTemperateGrowth.const q).sub Function.HasTemperateGrowth.id')
    (show Isometry (fun y => q-y) from
      by simpa [Function.comp_def, sub_eq_add_neg] using (isometry_add_left q).comp isometry_neg).antilipschitzWith g
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) u
    (SchwartzMap.postcompCLM Complex.conjCLE.toContinuousLinearMap v)

theorem schwartzSlice_eq (f g : 𝓢(ℝ, ℂ)) (q : ℝ) :
    ⇑(schwartzSlice f g q) = correlation f g q := by
  rfl

theorem wigner_fourier {h : ℝ} (hh : 0 < h) (f g : ℝ → ℂ) (q p : ℝ) :
    wigner h f g q p = ((π*h:ℝ):ℂ)⁻¹ * 𝓕 (correlation f g q) (p/(π*h)) := by
  have he (y : ℝ) :
      oscillation h p y * f (q+y/2) * conj (g (q-y/2)) =
      Complex.exp (((-2*π*(y/2)*(p/(π*h)) : ℝ):ℂ)*Complex.I) • correlation f g q (y/2) := by
    rw [oscillation, correlation, smul_eq_mul, mul_assoc, ← Complex.ofReal_neg,
      show -(p*y/h) = -2*π*(y/2)*(p/(π*h)) by have := pi_pos; field_simp]
  rw [wigner, Real.fourier_real_eq_integral_exp_smul]
  simp_rw [he]
  rw [Measure.integral_comp_div (fun x : ℝ =>
    Complex.exp (((-2*π*x*(p/(π*h)) : ℝ):ℂ)*Complex.I) • correlation f g q x) 2,
    abs_of_pos (by norm_num : (0:ℝ)<2), Complex.real_smul]
  push_cast
  simp only [mul_inv_rev]
  ring

theorem wigner_momentum_integrable {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (q : ℝ) :
    Integrable (wigner h f g q) := by
  have he : wigner h f g q = fun p =>
      ((π*h:ℝ):ℂ)⁻¹ * 𝓕 (schwartzSlice f g q) (p/(π*h)) := by
    funext p
    rw [wigner_fourier hh, SchwartzMap.fourier_coe, schwartzSlice_eq]
  rw [he]
  exact ((integrable_comp_div_iff _ (show π*h ≠ 0 by positivity)).mpr
    (𝓕 (schwartzSlice f g q)).integrable).const_mul _

theorem integral_fourier_zero (f : 𝓢(ℝ, ℂ)) : (∫ p : ℝ, 𝓕 f p) = f 0 := by
  have he := congrArg (fun g : 𝓢(ℝ, ℂ) => g 0) (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) f)
  simpa only [SchwartzMap.fourierInv_coe, Real.fourierInv_eq', inner_zero_right, mul_zero,
    Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] using he

theorem wigner_marginal {h : ℝ} (hh : 0 < h) (f g : 𝓢(ℝ, ℂ)) (q : ℝ) :
    (∫ p : ℝ, wigner h f g q p) = f q * conj (g q) := by
  simp_rw [wigner_fourier hh, ← schwartzSlice_eq, ← SchwartzMap.fourier_coe]
  rw [integral_const_mul, Measure.integral_comp_div ⇑(𝓕 (schwartzSlice f g q) : 𝓢(ℝ, ℂ)) (π*h),
    abs_of_pos (show 0 < π*h by positivity), Complex.real_smul, integral_fourier_zero,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity)), schwartzSlice_eq,
    correlation, add_zero, sub_zero]

#print axioms wigner_fourier
#print axioms wigner_momentum_integrable
#print axioms wigner_marginal
end Wigner.Fock
