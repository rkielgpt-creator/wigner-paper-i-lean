module
public import OpposingShellOffPosition

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory ContinuousLinearMap
variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
variable {R k M : ℝ} {w : ℕ}

open FourierTransform SchwartzMap
open scoped ContDiff

theorem distribution_ae (g : Data X) (F : X → ℂ) (hc : Continuous F)
    (h : ∀ φ : 𝓢(X,ℂ), Lp.toTemperedDistribution g φ = ∫ x, φ x • F x) :
    ∀ᵐ x, g x = F x := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp g).locallyIntegrable (by norm_num)
  · exact hc.locallyIntegrable
  intro f h₁ h₂
  have ha : HasCompactSupport (Complex.ofRealCLM ∘ f) := h₂.comp_left rfl
  have hb : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ f) := by fun_prop
  simpa [Lp.toTemperedDistribution_apply] using h (ha.toSchwartzMap hb)

theorem fourier_swap {f g : X → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕 f x • g x) = ∫ x, f x • 𝓕 g x := by
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=innerₗ X)
    Real.continuous_fourierChar continuous_inner hf hg
  rw [flip_innerₗ] at h
  exact h

theorem inverse_swap {f g : X → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x, 𝓕⁻ f x • g x) = ∫ x, f x • 𝓕⁻ g x := by
  have he : (-innerₗ X).flip = -innerₗ X := by
    ext x y
    exact congrArg Neg.neg (real_inner_comm x y)
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L:=-innerₗ X)
    Real.continuous_fourierChar continuous_inner.neg hf hg
  rw [he] at h
  exact h

theorem transform_continuous {f : X → ℂ} (hf : Integrable f) : Continuous (𝓕 f) :=
  VectorFourier.fourierIntegral_continuous (L:=innerₗ X)
    Real.continuous_fourierChar continuous_inner hf

theorem pl_ae (f : Data X) (hf : Integrable (fun x => f x)) :
    ∀ᵐ x, pl X f x = 𝓕 (fun y => f y) x := by
  apply distribution_ae (𝓕 f) _ (transform_continuous hf)
  intro φ
  rw [← Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply,
    Lp.toTemperedDistribution_apply,SchwartzMap.fourier_coe]
  exact fourier_swap φ.integrable hf

theorem pl_inv_ae (f : Data X) (hf : Integrable (fun x => f x)) :
    ∀ᵐ x, (pl X).symm f x = 𝓕⁻ (fun y => f y) x := by
  have hc : Continuous (𝓕⁻ (fun y => f y)) := by
    exact VectorFourier.fourierIntegral_continuous (L:=-innerₗ X)
      Real.continuous_fourierChar continuous_inner.neg hf
  apply distribution_ae (𝓕⁻ f) _ hc
  intro φ
  rw [← Lp.fourierInv_toTemperedDistribution_eq,TemperedDistribution.fourierInv_apply,
    Lp.toTemperedDistribution_apply,SchwartzMap.fourierInv_coe]
  exact inverse_swap φ.integrable hf

end Flandrin.OpposingShell
