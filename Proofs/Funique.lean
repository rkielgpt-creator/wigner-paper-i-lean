module
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Complex MeasureTheory SchwartzMap Real
open scoped FourierTransform SchwartzMap ContDiff
noncomputable section
/-- L¹ Fourier uniqueness without assuming the function is pointwise continuous.
Compactly supported smooth tests are transformed by Schwartz Fourier inversion. -/
theorem ae_zero_of_fourier_zero {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (f : V → ℂ) (hf : Integrable f)
    (hz : ∀ ξ, 𝓕 f ξ = 0) : ∀ᵐ x, f x = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hf.locallyIntegrable
  intro g hs hc
  have hc' : HasCompactSupport (Complex.ofRealCLM ∘ g) := hc.comp_left rfl
  have hs' : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let ψ := hc'.toSchwartzMap hs'
  let G : 𝓢(V,ℂ) := 𝓕⁻ ψ
  have H : (∫ ξ, (𝓕 f ξ)*(G ξ)) = ∫ x, f x*(𝓕 G x) := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
      (L := innerₗ V) continuous_fourierChar continuous_inner hf G.integrable
  have hG : 𝓕 G = ψ := FourierTransform.fourier_fourierInv_eq ψ
  simp_rw [hz,zero_mul, integral_zero,hG] at H
  simpa [ψ,Complex.real_smul,mul_comm] using H.symm
#print axioms ae_zero_of_fourier_zero
end
end Flandrin
