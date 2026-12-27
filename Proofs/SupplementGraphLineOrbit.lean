module
public import SupplementGraphLineProjection

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

variable {G Y : Type*} [MeasurableSpace G] [Mul G]
  {μ : Measure G} {S T : Set G} {g : ℝ → G} {K : ℝ → ℂ} {L : ℝ}

def LineScalar (μ : Measure G) (S T : Set G) (g : ℝ → G) (K : ℝ → ℂ) (L : ℝ) : Prop :=
  ∀ f : G → ℂ, Measurable f → Function.support f ⊆ T →
    localL2MassDot (μ.restrict T) f ≠ ∞ →
    localL2MassDot (μ.restrict S) (localScalarTranslationDot volume g K f) ≤
      ENNReal.ofReal (L^2) * localL2MassDot (μ.restrict T) f

section
variable [MeasurableSpace Y] [Group Y] [MeasurableMul₂ Y] {q : G → Y} {f : Y → ℂ}

theorem orbit_line_l2 (hq : Measurable q) (ht : MeasurableSet T)
    (hs : MeasurableSet S) (hf : Measurable f)
    (htr : ∀ h ∈ S, ∀ x : ℝ, K x ≠ 0 →
       h * g x ∈ T ∧
       q (h * g x) = q h * q (g x))
    (h : LineScalar μ S T g K L) (y : Y) :
    localL2MassDot (μ.restrict S) (fun h =>
      localScalarTranslationDot volume (q ∘ g)
        K f (y*q h)) ≤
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
  suffices localScalarTranslationDot volume (q ∘ g)
      K f (y*q u) =
      localScalarTranslationDot volume g
      K F u by rw [this]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hk : K x = 0
  · simp [hk]
  obtain ⟨hm',he'⟩ := htr u hu x hk
  rw [show F (u*g x) = f (y*q (u*g x))
    from indicator_of_mem hm' _,he',Function.comp_apply,mul_assoc]

end

variable [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [T2Space Y]
  (ν : Measure Y) [ν.IsHaarMeasure] (μ : Measure G) [SFinite μ]
  {q : G → Y} {W : Set Y} {f : Y → ℂ}

theorem line_scalar_lift (hq : Measurable q) (ht : MeasurableSet T)
    (hs : MeasurableSet S) (hw : MeasurableSet W)
    (hw₀ : ν W ≠ 0) (hw₁ : ν W ≠ ∞)
    (hg : Measurable g) (hK : Measurable K) (hf : Measurable f)
    (htr : ∀ h ∈ S, ∀ x : ℝ, K x ≠ 0 →
       h * g x ∈ T ∧
       q (h * g x) = q h * q (g x))
    (h : LineScalar μ S T g K L) :
    windowRatio ν μ q S * localL2MassDot ν
      (localScalarTranslationDot volume (q ∘ g)
        K f) ≤
    ((ENNReal.ofReal (L^2)+1)*windowRatio ν μ q T) * localL2MassDot ν f := by
  have hF := scalar_translation_measurable (ξ := volume)
    (hq.comp hg) hK hf
  rw [← window_pullback ν μ hq hw hw₀ hw₁ hF,mul_assoc,
    ← window_pullback ν μ hq hw hw₀ hw₁ hf,← lintegral_const_mul' _ _
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩)]
  exact lintegral_mono (orbit_line_l2 hq ht hs hf htr h)


#print axioms line_scalar_lift
end MatrixStreet
end Flandrin.Graph
