module
public import WignerSupplementGeneralArrayFarDot
public import WignerSupplementOrderedMaskAuthorVectorDot
public import CompareOrdered
public import WignerSupplementFiniteLocalMaskCLMDot

@[expose] public section

/-! Literal equality between the packed ordered finite mask and
the independent physical coordinates with arbitrary pair-indexed
profiles. The amplitude can be an arbitrary scalar coefficient
equal to a continuous extension on the support square. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set Flandrin.InverseCutoff
open scoped ComplexInnerProductSpace Topology BigOperators

theorem paperGapIndex_absolute_dot (p : MaskIndex) :
    gapIndex (absoluteOrderIndexDot p) = p := by
  unfold gapIndex absoluteOrderIndexDot
  exact Prod.ext rfl (by omega)

/-- Absolute scale pair ↔ larger scale and gap, with arbitrary
profiles attached to the selected pair. -/
theorem paperOrderedMaskCoeff_eq_array_dot (s : Finset MaskIndex)
    (ψ χ : MaskIndex → ℝ → ℂ) (f : ℝ × ℝ → ℂ)
    (A a b r : ℝ)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A)
    (hχ : ∀ p ∈ s, LocalBump (χ p) A)
    (hi : Integrable (fun z : MaskPoint s =>
      maskKernel s ψ χ a b r z * f (maskArgs r z.1 z.2)) (maskMeasure s)) :
    (∫ z : MaskPoint s, maskKernel s ψ χ a b r z * f (maskArgs r z.1 z.2)
      ∂maskMeasure s) =
      paperArrayCoefficientDot (absoluteOrderedMaskDot s) r a b
        (ψ ∘ gapIndex) (χ ∘ gapIndex) f := by
  unfold paperArrayCoefficientDot absoluteOrderedMaskDot maskMeasure
  erw [integral_prod _ hi,integral_count, Finset.sum_image absoluteOrderIndex_injective_dot.injOn,← Finset.sum_coe_sort s]
  apply Finset.sum_congr rfl
  rintro ⟨p,hp⟩ _
  dsimp only
  simp only [Function.comp_apply,paperGapIndex_absolute_dot]
  simp only [absoluteOrderIndexDot]
  have h₁ : ∀ t, t ∉ separatedBumpIntervalDot →
      paperModulatedBumpDot (ψ p) a (scale r p.1) t = 0 := by
    intro t ht
    rw [paperModulatedBumpDot,(hψ p hp).support t ht,zero_mul]
  have h₂ : ∀ t, t ∉ separatedBumpIntervalDot →
      paperModulatedBumpDot (χ p) b (scale r (p.1+p.2)) t = 0 := by
    intro t ht
    rw [paperModulatedBumpDot,(hχ p hp).support t ht,zero_mul]
  rw [separatedScaledBox_full_integral_dot _ _ _ _ _ h₁ h₂,
    separatedDyadicScale_author_eq_dot,separatedDyadicScale_author_eq_dot,
    Measure.volume_eq_prod]
  apply integral_congr_ae
  filter_upwards with z
  simp only [maskKernel,maskWeight,maskArgs,paperModulatedBumpDot,orderedScale_eq_dot,
    smul_eq_mul]
  ring

/-- The packed kernel times a globally continuous scalar function
is integrable by compact support separately on each finite fiber. -/
theorem paperOrderedMaskCoeff_integrable_dot (s : Finset MaskIndex)
    (ψ χ : MaskIndex → ℝ → ℂ) (f : ℝ × ℝ → ℂ)
    (A a b r : ℝ)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A)
    (hχ : ∀ p ∈ s, LocalBump (χ p) A) (hf : Continuous f) :
    Integrable (fun z : MaskPoint s =>
      maskKernel s ψ χ a b r z * f (maskArgs r z.1 z.2)) (maskMeasure s) := by
  have hc (p : ↥s) : Continuous (fun z : ℝ × ℝ =>
      maskWeight ψ χ a b r p z * f (maskArgs r p z)) :=
    (maskWeight_cont (hψ p p.2) (hχ p p.2) a b r).mul
      (hf.comp (show Continuous (maskArgs r p) by unfold maskArgs; fun_prop))
  have hm : Measurable (fun z : MaskPoint s =>
      maskKernel s ψ χ a b r z * f (maskArgs r z.1 z.2)) :=
    measurable_from_prod_countable_right fun p => (hc p).measurable
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨ae_of_all _ fun p => ?_, Integrable.of_finite⟩
  apply (hc p).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
  intro z hz
  exact maskWeight_support (hψ p p.2) (hχ p p.2) a b r (left_ne_zero_of_mul hz)

/-- Replace a scalar extension by the actual local coefficient only
on the true support square. Both integrability and equality are
proved before passing to the absolute-index sum. -/
theorem paperOrderedMaskCoeff_eq_local_array_dot (s : Finset MaskIndex)
    (ψ χ : MaskIndex → ℝ → ℂ) (F f : ℝ × ℝ → ℂ)
    (A a b r : ℝ) (hr : 0 < r)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A)
    (hχ : ∀ p ∈ s, LocalBump (χ p) A)
    (hF : Continuous F)
    (he : ∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r → F p = f p) :
    (∫ z : MaskPoint s, maskKernel s ψ χ a b r z * F (maskArgs r z.1 z.2)
      ∂maskMeasure s) =
      paperArrayCoefficientDot (absoluteOrderedMaskDot s) r a b
        (ψ ∘ gapIndex) (χ ∘ gapIndex) f := by
  have hpoint (z : MaskPoint s) :
      maskKernel s ψ χ a b r z * F (maskArgs r z.1 z.2) =
      maskKernel s ψ χ a b r z * f (maskArgs r z.1 z.2) := by
    by_cases hz : maskKernel s ψ χ a b r z = 0
    · simp [hz]
    have hh := maskArgs_small hr z.1
      (maskWeight_support (hψ z.1 z.1.2) (hχ z.1 z.1.2) a b r hz)
    rw [he _ hh.1 hh.2]
  have hi := (paperOrderedMaskCoeff_integrable_dot s ψ χ F A a b r hψ hχ hF).congr
    (Filter.Eventually.of_forall hpoint)
  rw [integral_congr_ae (Filter.Eventually.of_forall hpoint)]
  exact paperOrderedMaskCoeff_eq_array_dot s ψ χ f A a b r hψ hχ hi

theorem paperOrderedCLM_physical_coeff_dot {d : ℕ} (P Q : Mat d)
    (U : LocalFamily d) (s : Finset MaskIndex)
    (ψ χ : MaskIndex → ℝ → ℂ) (A a b r : ℝ) (hr : 0 < r)
    (hU : ∀ v : PhysicalH d, Continuous (fun p : ℝ × ℝ => U p.1 p.2 v))
    (he : ∀ p : ℝ × ℝ, |p.1| ≤ 2*r → |p.2| ≤ 2*r →
      U p.1 p.2 = physicalPair P Q p.1 p.2)
    (hψ : ∀ p ∈ s, LocalBump (ψ p) A)
    (hχ : ∀ p ∈ s, LocalBump (χ p) A) (v u : PhysicalH d) :
    ⟪v,finiteLocalMaskCLMDot U s ψ χ A a b r hU hψ hχ u⟫ =
      paperArrayCoefficientDot (absoluteOrderedMaskDot s) r a b
        (ψ ∘ gapIndex) (χ ∘ gapIndex) (fun p => ⟪v,localPhysical P Q p u⟫) := by
  rw [finiteLocalMaskCLM_coeff_dot]
  exact paperOrderedMaskCoeff_eq_local_array_dot s ψ χ
    (fun p => ⟪v,U p.1 p.2 u⟫) (fun p => ⟪v,localPhysical P Q p u⟫)
    A a b r hr hψ hχ (continuous_const.inner (hU u))
    (fun p hx hy => by rw [he p hx hy]; rfl)

#print axioms paperGapIndex_absolute_dot
#print axioms paperOrderedMaskCoeff_eq_array_dot
#print axioms paperOrderedMaskCoeff_integrable_dot
#print axioms paperOrderedMaskCoeff_eq_local_array_dot
#print axioms paperOrderedCLM_physical_coeff_dot
end Flandrin.Graph
