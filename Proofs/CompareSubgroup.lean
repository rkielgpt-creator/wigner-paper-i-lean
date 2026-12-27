module
public import ComparePullback

@[expose] public section

/-! Scalar restriction to a subgroup. Finite masks allow direct
testing on the restricted orbit of an arbitrary scalar function. -/
noncomputable section
namespace Flandrin.Graph
open Filter Set MeasureTheory Wigner.SupplementPV
open scoped Topology ENNReal
variable {G Y : Type*} [MeasurableSpace Y] [MeasurableSpace G]
  {μ : Measure G} {ν : Measure Y} {q : G → Y} {S T : Set G} {W : Set Y}
  {f : Y → ℂ} {L : ℝ}

theorem local_mass_support (hw : MeasurableSet W) (hs : Function.support f ⊆ W) :
    localL2MassDot ν f = localL2MassDot (ν.restrict W) f := by
  unfold localL2MassDot
  rw [← lintegral_indicator hw]
  apply lintegral_congr
  intro y
  by_cases hy : y ∈ W
  · rw [indicator_of_mem hy]
  · rw [indicator_of_notMem hy,Function.notMem_support.mp (mt (@hs y) hy)]
    simp

variable [Mul G] [Group Y] [MeasurableMul₂ Y] {g : ℝ × ℝ → G}
  {s : Finset MaskIndex} {ψ χ : MaskIndex → ℝ → ℂ} {a b r : ℝ}

theorem orbit_scalar_l2 (hq : Measurable q) (ht : MeasurableSet T)
    (hs : MeasurableSet S) (hf : Measurable f)
    (htr : ∀ h ∈ S, ∀ x : MaskPoint s, maskKernel s ψ χ a b r x ≠ 0 →
       h * maskMap s g r x ∈ T ∧
       q (h * maskMap s g r x) = q h * q (maskMap s g r x))
    (h : ScalarMaskEstimate μ S T g s ψ χ a b r L) (y : Y) :
    localL2MassDot (μ.restrict S) (fun h =>
      localScalarTranslationDot (maskMeasure s) (q ∘ maskMap s g r)
        (maskKernel s ψ χ a b r) f (y*q h)) ≤
      (ENNReal.ofReal (L^2)+1) * localL2MassDot (μ.restrict T) (fun h => f (y*q h)) := by
  let F : G → ℂ := T.indicator (fun h => f (y*q h))
  have hm : Measurable F := (hf.comp (measurable_const.mul hq)).indicator ht
  have hT : Function.support F ⊆ T := support_indicator_subset
  have he : localL2MassDot (μ.restrict T) (fun h => f (y*q h)) =
      localL2MassDot (μ.restrict T) F := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem ht] with u hu
    rw [show F u = f (y*q u) from indicator_of_mem hu _]
  rw [he]
  by_cases hi : localL2MassDot (μ.restrict T) F = ∞
  · rw [hi,ENNReal.mul_top (by positivity)]
    exact le_top
  refine le_trans ?_ ((h F hm hT hi).trans (mul_le_mul_left
    (le_add_of_nonneg_right (zero_le_one' ℝ≥0∞)) _))
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem hs] with u hu
  suffices localScalarTranslationDot (maskMeasure s) (q ∘ maskMap s g r)
      (maskKernel s ψ χ a b r) f (y*q u) =
      localScalarTranslationDot (maskMeasure s) (maskMap s g r)
      (maskKernel s ψ χ a b r) F u by rw [this]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hk : maskKernel s ψ χ a b r x = 0
  · simp [hk]
  obtain ⟨hm',he'⟩ := htr u hu x hk
  rw [show F (u*maskMap s g r x) = f (y*q (u*maskMap s g r x))
    from indicator_of_mem hm' _,he',Function.comp_apply,mul_assoc]

#print axioms orbit_scalar_l2
end Flandrin.Graph
