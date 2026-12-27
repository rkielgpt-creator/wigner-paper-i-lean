module
public import OpposingQuadraticCutoff
public import Mathlib.Analysis.Fourier.LpSpace

@[expose] public section

/-! The normalized Fourier shell in the small-output region.
We use the Fourier transform on L², identified almost everywhere
with the usual integral on L¹ ∩ L². -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Topology LineDeriv Set
open scoped SchwartzMap RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

abbrev Space (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] :=
  Lp ℂ 2 (volume : Measure V)

theorem lp_fourier {f : V → ℂ} (hf : Integrable f) (h₂ : MemLp f 2) :
    (𝓕 (h₂.toLp f) : Space V) =ᵐ[volume] 𝓕 f := by
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  apply ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by simp))
    hc.locallyIntegrable
  intro g hg hgc
  have h₁ : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  let u := h₁.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  calc
    _ = Lp.toTemperedDistribution (𝓕 (h₂.toLp f)) u := by
      rw [Lp.toTemperedDistribution_apply]
      simp [u]
    _ = Lp.toTemperedDistribution (h₂.toLp f) (𝓕 u) := by
      rw [← Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_apply]
    _ = ∫ x, 𝓕 u x • f x := by
      rw [Lp.toTemperedDistribution_apply]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx]
    _ = ∫ x, u x • 𝓕 f x := by
      simpa using! VectorFourier.integral_fourierIntegral_smul_eq_flip
        (L := innerₗ V) continuous_fourierChar continuous_inner u.integrable hf
    _ = _ := by simp [u]

theorem ltwo_eq {f : V → ℂ} (hf : MemLp f 2) : ltwo f = ‖hf.toLp f‖ := by
  have he : inner ℂ (hf.toLp f) (hf.toLp f) = ((ltwo f ^ 2 : ℝ):ℂ) := by
    rw [L2.inner_def,ltwo_sq,← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx,inner_self_eq_norm_sq_to_K]
    simp
  rw [inner_self_eq_norm_sq_to_K] at he
  have h : ‖hf.toLp f‖^2 = ltwo f ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_pow]
    exact he
  exact (sq_eq_sq₀ (ltwo_nonneg _) (norm_nonneg _)).mp h.symm

/-- The multiplier is a contraction supported away from low frequencies
in the normalized coordinates. -/
def Shell (L r : ℝ) (T : Space V →L[ℂ] Space V) : Prop :=
  ∃ m : V → ℂ, (∀ ξ, ‖m ξ‖ ≤ 1) ∧ (∀ ξ, ‖ξ‖ < r → m ξ = 0) ∧
    ∀ f, ∀ᵐ ξ, (𝓕 (T f) : Space V) ξ = m (L⁻¹ • ξ) * (𝓕 f : Space V) ξ

variable {L r : ℝ} {T : Space V →L[ℂ] Space V}

theorem Shell.bound (h : Shell L r T) (f : Space V) : ‖T f‖ ≤ ‖f‖ := by
  obtain ⟨m,hm,_,he⟩ := h
  rw [← Lp.norm_fourier_eq f,← Lp.norm_fourier_eq (T f)]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [he f] with ξ hξ
  rw [hξ,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hm _)

theorem Shell.kill (h : Shell L r T) {Q : 𝓢(V,ℂ)} (hQ : ∀ ξ, r ≤ ‖ξ‖ → Q ξ = 0)
    {f : V → ℂ} (hc : Continuous f) (hi : Integrable f)
    (h₂ : MemLp (multiplier Q L⁻¹ f) 2) :
    T (h₂.toLp _) = 0 := by
  obtain ⟨m,_,hm,he⟩ := h
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  rw [map_zero]
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [he (h₂.toLp _),lp_fourier (multiplier_integrable Q _ hc hi) h₂] with ξ hξ hf
  change (𝓕 (T (h₂.toLp _)) : Space V) ξ = 0
  rw [hξ,hf,multiplier_fourier Q _ hc hi]
  rcases lt_or_ge ‖L⁻¹ • ξ‖ r with h₁ | h₁
  · rw [hm _ h₁,zero_mul]
  · rw [hQ _ h₁,zero_mul,mul_zero]

#print axioms lp_fourier
#print axioms Shell.kill
end Flandrin.OpposingCutoff.Small
