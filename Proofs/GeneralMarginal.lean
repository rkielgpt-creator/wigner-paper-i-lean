module
public import CorrelationTest
public import Mathlib.MeasureTheory.Function.AEEqOfIntegral

@[expose] public section

/-! Almost-everywhere marginal for pairs of L² vectors with integrable Wigner transform. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped ComplexConjugate

theorem testSlice_fourier (f g : WaveSpace) {S : Set ℝ} (hS : volume S < ⊤) (ξ : ℝ) :
    𝓕 (testSlice f g S) ξ = ∫ q in S, 𝓕 (correlation f g q) ξ := by
  let A := fun y : ℝ => Complex.exp (((-2*π*y*ξ : ℝ):ℂ)*Complex.I)
  let J := fun (q y : ℝ) => A y • correlation f g q y
  have hm : StronglyMeasurable (Function.uncurry J) := by
    have hc : Continuous (fun z : ℝ × ℝ => A z.2) := by unfold A; fun_prop
    exact hc.stronglyMeasurable.smul (correlation_measurable f g)
  have hi : Integrable (Function.uncurry J) ((volume.restrict S).prod volume) := by
    apply (correlation_test_integrable f g hS).mono hm.aestronglyMeasurable
    filter_upwards with z
    simp only [Function.uncurry, J, norm_smul, A, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact le_rfl
  simp_rw [Real.fourier_real_eq_integral_exp_smul, testSlice, ← integral_smul]
  exact (integral_integral_swap hi).symm

private theorem testScaled_integral {h : ℝ} (hh : 0 < h) (f g : WaveSpace)
    {S : Set ℝ} (hS : volume S < ⊤) (p : ℝ) :
    (∫ q in S, wigner h f g q p) =
      ((π*h:ℝ):ℂ)⁻¹ * 𝓕 (testSlice f g S) (p/(π*h)) := by
  simp_rw [wigner_fourier hh, integral_const_mul, testSlice_fourier f g hS]

theorem test_marginal {h : ℝ} (hh : 0 < h) (f g : WaveSpace)
    (hw : Integrable (Function.uncurry (wigner h f g)))
    {S : Set ℝ} (hS : volume S < ⊤) :
    (∫ q in S, ∫ p, wigner h f g q p) = ∫ q in S, f q * conj (g q) := by
  have hσ := show π*h ≠ 0 by positivity
  have hσ' := Complex.ofReal_ne_zero.mpr hσ
  have hs : Integrable (Function.uncurry (wigner h f g)) ((volume.restrict S).prod volume) :=
    hw.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hp : Integrable (fun p : ℝ => ∫ q in S, wigner h f g q p) := hs.integral_prod_right
  have ht : Integrable (testSlice f g S) := (correlation_test_integrable f g hS).integral_prod_right
  have hf : Integrable (𝓕 (testSlice f g S)) := by
    apply (integrable_comp_div_iff _ hσ).mp
    have hi := hp.const_mul ((π*h:ℝ):ℂ)
    simpa only [testScaled_integral hh f g hS, mul_inv_cancel_left₀ hσ'] using hi
  have hzero : (∫ p : ℝ, 𝓕 (testSlice f g S) p) = testSlice f g S 0 := by
    have hv := ht.fourierInv_fourier_eq hf ((testSlice_continuous f g S).continuousAt (x:=0))
    simpa only [Real.fourierInv_eq', inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_smul] using hv
  rw [integral_integral_swap hs]
  simp_rw [testScaled_integral hh f g hS]
  rw [integral_const_mul, Measure.integral_comp_div (𝓕 (testSlice f g S)) (π*h),
    abs_of_pos (show 0 < π*h by positivity), Complex.real_smul,
    inv_mul_cancel_left₀ hσ', hzero]
  simp [testSlice, correlation]

theorem wignerLp_marginal_ae {h : ℝ} (hh : 0 < h) (f g : WaveSpace)
    (hw : Integrable (Function.uncurry (wigner h f g))) :
    (fun q => ∫ p, wigner h f g q p) =ᵐ[volume] fun q => f q * conj (g q) := by
  have hg : Integrable (fun q => f q * conj (g q)) := by
    have hw' := (Lp.memLp f).integrable_mul (Lp.memLp g).star
    simpa only [Pi.mul_def, Pi.star_def, Complex.star_def] using hw'
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun _ _ _ => hw.integral_prod_left.integrableOn)
    (fun _ _ _ => hg.integrableOn)
    (fun _ _ hs => test_marginal hh f g hw hs)

#print axioms testSlice_fourier
#print axioms test_marginal
#print axioms wignerLp_marginal_ae
end Wigner.Fock
