module
public import CompareSubgroup

@[expose] public section

/-! Passage from the scalar estimate on a subgroup to its ambient
right translations. The constant depends only on the fixed windows
and measures. -/
noncomputable section
namespace Flandrin.Graph
open Filter Set MeasureTheory Wigner.SupplementPV
open scoped Topology ENNReal

theorem absorb_window {A B : ℝ≥0∞} (hA : A ≠ 0) (ha : A ≠ ∞) (hb : B ≠ ∞) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ≥0∞, A*X ≤ B*Y → X ≤ ENNReal.ofReal (C^2)*Y := by
  refine ⟨Real.sqrt (B/A).toReal,Real.sqrt_nonneg _,?_⟩
  intro X Y h
  rw [Real.sq_sqrt ENNReal.toReal_nonneg,ENNReal.ofReal_toReal
    (ENNReal.div_ne_top hb hA)]
  apply (ENNReal.mul_le_mul_iff_right hA ha).mp
  rw [← mul_assoc,ENNReal.mul_div_cancel hA ha]
  exact h

variable {G Y : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
  [LocallyCompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [SecondCountableTopology Y] [T2Space Y]
  (ν : Measure Y) [ν.IsHaarMeasure] [MeasurableSpace G] [Mul G]
  (μ : Measure G) [SFinite μ] {q : G → Y} {S T : Set G} {W : Set Y}
  {g : ℝ × ℝ → G} {f : Y → ℂ}
  {s : Finset MaskIndex} {ψ χ : MaskIndex → ℝ → ℂ} {a b r L : ℝ}

theorem weighted_scalar_lift (hq : Measurable q) (ht : MeasurableSet T)
    (hs : MeasurableSet S) (hw : MeasurableSet W)
    (hw₀ : ν W ≠ 0) (hw₁ : ν W ≠ ∞)
    (hg : Measurable g) (hK : Measurable (maskKernel s ψ χ a b r)) (hf : Measurable f)
    (htr : ∀ h ∈ S, ∀ x : MaskPoint s, maskKernel s ψ χ a b r x ≠ 0 →
       h * maskMap s g r x ∈ T ∧
       q (h * maskMap s g r x) = q h * q (maskMap s g r x))
    (h : ScalarMaskEstimate μ S T g s ψ χ a b r L) :
    windowRatio ν μ q S * localL2MassDot ν
      (localScalarTranslationDot (maskMeasure s) (q ∘ maskMap s g r)
        (maskKernel s ψ χ a b r) f) ≤
    ((ENNReal.ofReal (L^2)+1)*windowRatio ν μ q T) * localL2MassDot ν f := by
  let : SFinite (maskMeasure s) := by unfold maskMeasure; infer_instance
  have hF := scalar_translation_measurable (ξ := maskMeasure s)
    (hq.comp (maskMap_measurable s hg r)) hK hf
  rw [← window_pullback ν μ hq hw hw₀ hw₁ hF,mul_assoc,
    ← window_pullback ν μ hq hw hw₀ hw₁ hf,← lintegral_const_mul' _ _
      (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩)]
  exact lintegral_mono (orbit_scalar_l2 hq ht hs hf htr h)

#print axioms weighted_scalar_lift
end Flandrin.Graph
