module
public import OpposingTemporalMixed

@[expose] public section

/-!
Paper I supplement, Lemma 6.2. Control a continuous error kernel with
square modulus bounded by a multiple of (1 + ξ²)⁻¹. The proof includes
the energy integral, so the estimate applies to every L² input.
-/
noncomputable section
namespace Flandrin.OpposingTemporal
open MeasureTheory Real Set
open Flandrin.OpposingCutoff
open scoped Interval ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace

variable {a b : ℝ} {K : ℝ → ℝ → ℂ}

theorem ltwo_toLp {f : ℝ → ℂ} (hf : MemLp f 2) : ltwo f = ‖hf.toLp f‖ := by
  have he : ⟪hf.toLp f,hf.toLp f⟫_ℂ = ((ltwo f ^ 2 : ℝ):ℂ) := by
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

theorem ltwo_add {f g : ℝ → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ltwo (f+g) ≤ ltwo f + ltwo g := by
  rw [ltwo_toLp (hf.add hg),ltwo_toLp hf,ltwo_toLp hg,hf.toLp_add hg]
  exact norm_add_le _ _

theorem vector_continuous (a b : ℝ) (hc : Continuous (Function.uncurry K)) :
    ∃ F : ℝ → energy a b, Continuous F ∧ ∀ x, ∀ᵐ w : Icc a b, F x w = conj (K x w) := by
  let k : C(ℝ × Icc a b,ℂ) :=
    ⟨fun p => conj (K p.1 p.2), Complex.conjCLE.continuous.comp
      (hc.comp (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))⟩
  have : IsFiniteMeasureOnCompacts (volume : Measure (Icc a b)) :=
    IsFiniteMeasureOnCompacts.comap' (volume : Measure ℝ) continuous_subtypeVal
      (MeasurableEmbedding.subtypeVal measurableSet_Icc)
  let J := ContinuousMap.toLp (E:=ℂ) 2 (volume : Measure (Icc a b)) ℂ
  exact ⟨fun x => J (k.curry x),J.continuous.comp k.curry.continuous,
    fun x => ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) volume (k.curry x)⟩

theorem kernel_error {B : ℝ} (hab : a ≤ b) (hB : 0 ≤ B)
    (hc : Continuous (Function.uncurry K))
    (hk : ∀ x, ∀ w ∈ Icc a b, ‖K x w‖^2 ≤ B^2 * (1+x^2)⁻¹)
    (u : energy a b) :
    MemLp (applyKernel K u) 2 ∧ ltwo (applyKernel K u) ≤ B * √(π*(b-a)) * ‖u‖ := by
  obtain ⟨F,hF,he⟩ := vector_continuous a b hc
  rw [apply_eq he]
  have hs (x : ℝ) : ‖F x‖^2 ≤ B^2 * (1+x^2)⁻¹ * (b-a) := by
    have h₁ : ‖⟪F x,F x⟫_ℂ‖ = ‖F x‖^2 := by rw [inner_self_eq_norm_sq_to_K]; simp
    rw [← h₁,gram_eq hab he,← abs_of_nonneg (sub_nonneg.mpr hab)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro w hw
    have hw' : w ∈ [[a,b]] := Ioc_subset_Icc_self hw
    rw [uIcc_of_le hab] at hw'
    rw [norm_mul,Complex.norm_conj,← sq]
    exact hk x w hw'
  let G : ℝ → ℂ := fun x => ⟪F x,u⟫_ℂ
  let C := B^2 * (b-a) * ‖u‖^2
  have hG : Continuous G := hF.inner continuous_const
  have hb (x : ℝ) : ‖G x‖^2 ≤ C * (1+x^2)⁻¹ := by
    have hl : ‖G x‖ ≤ ‖F x‖ * ‖u‖ := norm_inner_le_norm _ _
    refine (pow_le_pow_left₀ (norm_nonneg _) hl 2).trans ?_
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right (hs x) (sq_nonneg _)).trans (le_of_eq (by unfold C; ring))
  have hi := integrable_inv_one_add_sq.const_mul C
  have hj : Integrable (fun x => ‖G x‖^2) := hi.mono' (hG.norm.pow 2).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hb x)
  refine ⟨(memLp_two_iff_integrable_sq_norm hG.aestronglyMeasurable).mpr hj,?_⟩
  refine (sq_le_sq₀ (ltwo_nonneg _) (by positivity)).mp ?_
  rw [ltwo_sq,mul_pow,mul_pow,Real.sq_sqrt (mul_nonneg pi_pos.le (sub_nonneg.mpr hab))]
  refine (integral_mono hj hi hb).trans ?_
  rw [integral_const_mul,integral_univ_inv_one_add_sq]
  unfold C
  exact le_of_eq (by ring)

theorem kernel_integrable_apply (hc : Continuous (Function.uncurry K)) (u : energy a b) (x : ℝ) :
    Integrable (fun w : Icc a b => K x w * u w) := by
  obtain ⟨F,_,he⟩ := vector_continuous a b hc
  apply (L2.integrable_inner (𝕜:=ℂ) (F x) u).congr
  filter_upwards [he x] with w hw
  rw [RCLike.inner_apply', hw, starRingEnd_self_apply]

theorem kernel_add {J : ℝ → ℝ → ℂ} (hK : Continuous (Function.uncurry K))
    (hJ : Continuous (Function.uncurry J)) (u : energy a b) :
    applyKernel (K+J) u = applyKernel K u + applyKernel J u := by
  funext x
  simp only [applyKernel,Pi.add_apply,add_mul]
  exact integral_add (kernel_integrable_apply hK u x) (kernel_integrable_apply hJ u x)

#print axioms ltwo_add
#print axioms kernel_error
end Flandrin.OpposingTemporal
