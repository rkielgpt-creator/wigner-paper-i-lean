module
public import WignerSupplementDetAmplitudeSchwartzDot
public import WignerSupplementFiniteLocalMaskCLMDot
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Smooth-amplitude insertion by actual Fourier inversion.
Uniformity in both character frequencies is essential: inserting
the amplitude shifts the frequencies, not the dyadic profiles or
the finite mask. All integrals here are genuine Bochner integrals;
Fubini is justified by the L¹ transform and the finite-kernel L¹
majorant. -/

noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Complex Set Flandrin Flandrin.Graph
open scoped SchwartzMap FourierTransform ComplexInnerProductSpace

def localDualCharacterDot (ξ : LocalFourierPlaneDot) (p : ℝ × ℝ) : ℂ :=
  shiftCharacterDot (2*Real.pi*(WithLp.ofLp ξ).1) p.1 *
  shiftCharacterDot (2*Real.pi*(WithLp.ofLp ξ).2) p.2

theorem localDualCharacter_norm_dot (ξ : LocalFourierPlaneDot) (p : ℝ × ℝ) :
    ‖localDualCharacterDot ξ p‖ = 1 := by
  simp [localDualCharacterDot, norm_mul, shiftCharacter_norm_dot]

theorem localDualCharacter_continuous_dot :
    Continuous (fun p : LocalFourierPlaneDot × (ℝ × ℝ) =>
      localDualCharacterDot p.1 p.2) := by
  have h₁ : Continuous (fun p : LocalFourierPlaneDot × (ℝ × ℝ) =>
      (WithLp.ofLp p.1).1) :=
    (WithLp.fstL 2 ℝ ℝ ℝ).continuous.comp continuous_fst
  have h₂ : Continuous (fun p : LocalFourierPlaneDot × (ℝ × ℝ) =>
      (WithLp.ofLp p.1).2) :=
    (WithLp.sndL 2 ℝ ℝ ℝ).continuous.comp continuous_fst
  unfold localDualCharacterDot shiftCharacterDot
  fun_prop

theorem localDualCharacter_exp_dot (ξ : LocalFourierPlaneDot) (p : ℝ × ℝ) :
    localDualCharacterDot ξ p =
      Complex.exp ((↑(2*Real.pi*inner ℝ ξ (WithLp.toLp 2 p)) : ℂ)*Complex.I) := by
  unfold localDualCharacterDot shiftCharacterDot
  rw [← Complex.exp_add, WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_toLp, Real.inner_apply]
  congr 1
  push_cast
  ring

def localFourierDensityDot (μ : 𝓢(LocalFourierPlaneDot,ℂ)) :
    LocalFourierPlaneDot → ℂ := ⇑(𝓕 μ : 𝓢(LocalFourierPlaneDot,ℂ))

theorem localFourierDensity_integrable_dot (μ : 𝓢(LocalFourierPlaneDot,ℂ)) :
    Integrable (localFourierDensityDot μ) volume := (𝓕 μ).integrable

theorem localFourierDensity_continuous_dot (μ : 𝓢(LocalFourierPlaneDot,ℂ)) :
    Continuous (localFourierDensityDot μ) := (𝓕 μ).continuous

theorem localSchwartzFourierExpansion_dot (μ : 𝓢(LocalFourierPlaneDot,ℂ))
    (p : ℝ × ℝ) :
    μ (WithLp.toLp 2 p) =
      ∫ ξ, localFourierDensityDot μ ξ * localDualCharacterDot ξ p := by
  have ht : Integrable (𝓕 (μ : LocalFourierPlaneDot → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 μ).integrable
  have hi := congrFun (μ.continuous.fourierInv_fourier_eq μ.integrable ht)
    (WithLp.toLp 2 p)
  rw [Real.fourierInv_eq'] at hi
  rw [← hi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ξ => by
    simp only [localDualCharacter_exp_dot, localFourierDensityDot, SchwartzMap.fourier_coe,
      smul_eq_mul, mul_comm]

/-- Fourier insertion on any finite-integral measure space.
In particular this applies to the author's finite mask measure,
not only to a rectangular independent array. -/
theorem localFourierInsertion_dot {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν]
    (μ : 𝓢(LocalFourierPlaneDot,ℂ)) (g : X → ℝ × ℝ) (hg : Measurable g)
    (k : X → ℂ) (hk : Integrable k ν) :
    (∫ x, μ (WithLp.toLp 2 (g x)) * k x ∂ν) =
      ∫ ξ, localFourierDensityDot μ ξ *
        (∫ x, localDualCharacterDot ξ (g x) * k x ∂ν) := by
  let D := localFourierDensityDot μ
  let f : LocalFourierPlaneDot × X → ℂ :=
    fun p => D p.1 * (localDualCharacterDot p.1 (g p.2) * k p.2)
  have hc : Measurable (fun p : LocalFourierPlaneDot × X =>
      localDualCharacterDot p.1 (g p.2)) :=
    localDualCharacter_continuous_dot.measurable.comp
      (measurable_fst.prodMk (hg.comp measurable_snd))
  have hd := localFourierDensity_integrable_dot μ
  have hf : Integrable f (volume.prod ν) := by
    apply (hd.norm.mul_prod hk.norm).mono'
      ((hd.aestronglyMeasurable.comp_fst).mul
        (hc.aestronglyMeasurable.mul hk.aestronglyMeasurable.comp_snd))
    exact Filter.Eventually.of_forall fun p => by
      change ‖D p.1 * (localDualCharacterDot p.1 (g p.2) * k p.2)‖ ≤ ‖D p.1‖ * ‖k p.2‖
      simp only [norm_mul,localDualCharacter_norm_dot,one_mul,le_refl]
  calc
    _ = ∫ x, ∫ ξ, f (ξ,x) ∂volume ∂ν := by
      apply integral_congr_ae
      filter_upwards with x
      unfold f D
      simp_rw [← mul_assoc, integral_mul_const]
      rw [← localSchwartzFourierExpansion_dot μ (g x)]
    _ = ∫ p, f p ∂(volume.prod ν) := (integral_prod_symm _ hf).symm
    _ = ∫ ξ, ∫ x, f (ξ,x) ∂ν ∂volume := integral_prod _ hf
    _ = _ := by
      simp_rw [f, D, integral_const_mul]

theorem localFourierInsertion_bound_dot {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [SFinite ν]
    (μ : 𝓢(LocalFourierPlaneDot,ℂ)) (g : X → ℝ × ℝ) (hg : Measurable g)
    (k : X → ℂ) (hk : Integrable k ν) (B : ℝ) (hB : 0 ≤ B)
    (hbound : ∀ ξ, ‖∫ x, localDualCharacterDot ξ (g x) * k x ∂ν‖ ≤ B) :
    ‖∫ x, μ (WithLp.toLp 2 (g x)) * k x ∂ν‖ ≤
      (∫ ξ, ‖localFourierDensityDot μ ξ‖) * B := by
  rw [localFourierInsertion_dot ν μ g hg k hk, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    ((localFourierDensity_integrable_dot μ).norm.mul_const B) ?_
  exact Filter.Eventually.of_forall fun ξ => by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hbound ξ) (norm_nonneg _)

theorem localCharacter_shift_dot (a b δ t : ℝ) :
    shiftCharacterDot ((a+b)*δ) t =
      shiftCharacterDot (a*δ) t * shiftCharacterDot b (δ*t) := by
  unfold shiftCharacterDot
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem localMaskKernel_shift_dot (s : Finset MaskIndex)
    (ψ χ : MaskIndex → ℝ → ℂ) (a b r : ℝ)
    (ξ : LocalFourierPlaneDot) (z : MaskPoint s) :
    localDualCharacterDot ξ (maskArgs r z.1 z.2) *
      maskKernel s ψ χ a b r z =
    maskKernel s ψ χ
      (a+2*Real.pi*(WithLp.ofLp ξ).1)
      (b+2*Real.pi*(WithLp.ofLp ξ).2) r z := by
  unfold localDualCharacterDot maskKernel maskWeight maskArgs
  rw [localCharacter_shift_dot, localCharacter_shift_dot]
  ring

/-- Insert a fixed compact smooth amplitude into the *same* finite
mask, using only the uniform operator bound for every character.
No independent-profile assumption is needed at this algebraic step. -/
theorem finiteLocalMaskSchwartzAmplitude_bound_dot {d : ℕ}
    (U : LocalFamily d) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ)
    (P r B : ℝ) (hB : 0 ≤ B)
    (hU : ∀ v, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (hψ : ∀ p ∈ s, LocalBump (ψ p) P)
    (hχ : ∀ p ∈ s, LocalBump (χ p) P)
    (hbound : ∀ a b : ℝ, ‖finiteLocalMaskCLMDot U s ψ χ P a b r hU hψ hχ‖ ≤ B)
    (μ : 𝓢(LocalFourierPlaneDot,ℂ)) (a b : ℝ) (v u : PhysicalH d) :
    ‖∫ z : MaskPoint s, μ (WithLp.toLp 2 (maskArgs r z.1 z.2)) *
      (maskKernel s ψ χ a b r z *
        ⟪v,U (maskArgs r z.1 z.2).1 (maskArgs r z.1 z.2).2 u⟫)
        ∂maskMeasure s‖ ≤
      (∫ ξ, ‖localFourierDensityDot μ ξ‖) * (B*‖v‖*‖u‖) := by
  let _ : SFinite (maskMeasure s) := by unfold maskMeasure; infer_instance
  let g : MaskPoint s → ℝ × ℝ := maskMap s id r
  let k : MaskPoint s → ℂ := fun z => maskKernel s ψ χ a b r z *
    ⟪v,U (g z).1 (g z).2 u⟫
  have hg : Measurable g := maskMap_measurable s measurable_id r
  have hv := finiteLocalMaskVector_integrable_dot hU hψ hχ a b r u
  have hk : Integrable k (maskMeasure s) := by
    apply ((innerSL ℂ v).integrable_comp hv).congr
    exact Filter.Eventually.of_forall fun z => by
      simp [k, g, maskMap, innerSL_apply_apply, inner_smul_right]
  refine localFourierInsertion_bound_dot (maskMeasure s) μ g hg k hk
    (B*‖v‖*‖u‖) (by positivity) ?_
  intro ξ
  let a' := a+2*Real.pi*(WithLp.ofLp ξ).1
  let b' := b+2*Real.pi*(WithLp.ofLp ξ).2
  have he :
      (∫ z, localDualCharacterDot ξ (g z) * k z ∂maskMeasure s) =
        ⟪v,finiteLocalMaskCLMDot U s ψ χ P a' b' r hU hψ hχ u⟫ := by
    rw [finiteLocalMaskCLM_coeff_dot]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun z => by
      dsimp only [k,g,maskMap,id_eq,a',b']
      rw [← mul_assoc, localMaskKernel_shift_dot]
  rw [he]
  refine (norm_inner_le_norm _ _).trans ?_
  calc
    _ ≤ ‖v‖ * (B*‖u‖) := mul_le_mul_of_nonneg_left
      ((finiteLocalMaskCLMDot U s ψ χ P a' b' r hU hψ hχ).le_of_opNorm_le
        (hbound a' b') u) (norm_nonneg _)
    _ = _ := by ring

#print axioms localDualCharacter_exp_dot
#print axioms localSchwartzFourierExpansion_dot
#print axioms localFourierInsertion_dot
#print axioms localFourierInsertion_bound_dot
#print axioms localMaskKernel_shift_dot
#print axioms finiteLocalMaskSchwartzAmplitude_bound_dot
end Wigner.SupplementPV
