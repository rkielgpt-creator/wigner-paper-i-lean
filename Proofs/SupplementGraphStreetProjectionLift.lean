module
public import SupplementGraphStreetEuclidean

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet
open scoped Flandrin.Graph.MatrixStreet
theorem window_mass_bounds (q : M → SpGroup 1) (hq : Continuous q) {ρ : ℝ} (hr : 0 < ρ) :
    let C := windowRatio Measure.haar Measure.addHaar q (closedBall (1:M) ρ)
    C ≠ 0 ∧ C ≠ ∞ :=
  windowRatio_bounds Measure.haar Measure.addHaar (spWindow_compact 1 1)
    (spWindow_haar 1 one_pos).1 hq (isCompact_closedBall _ _)
    (matrix_window_meas _) (matrix_window_pos hr) (matrix_window_finite _)

theorem matrix_mask_lift (e L : ℝ) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ u C : ℝ, 0 < u ∧ 0 ≤ C ∧
      ∀ (r a b A : ℝ) (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      0 < r → r ≤ u → (∀ p ∈ s, LocalBump (ψ p) A) → (∀ p ∈ s, LocalBump (χ p) A) →
      ScalarMaskEstimate Measure.addHaar (closedBall (1:M) ρ) (closedBall (1:M) ρ)
        (modeMatrix e) s ψ χ a b r L →
      ScalarMaskEstimate Measure.haar (spWindow 1 1) (spWindow 1 1)
        (modeSurface e) s ψ χ a b r C := by
  obtain ⟨q,δ,hq,hδ,hd,hw⟩ := projection_windows e hr
  obtain ⟨h₁,h₂⟩ := window_mass_bounds q hq hδ
  have h₃ := (window_mass_bounds q hq hr).2
  have h₄ : ENNReal.ofReal (L^2)+1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  obtain ⟨C,hC,h⟩ := absorb_window h₁ h₂ (ENNReal.mul_ne_top h₄ h₃)
  refine ⟨δ/2,C,by positivity,hC,?_⟩
  intro r a b A s ψ χ hr' hu hψ hχ hscalar f hf hsupport _
  have hK : Measurable (maskKernel s ψ χ a b r) :=
    measurable_from_prod_countable_right fun p =>
      (maskWeight_cont (hψ p p.2) (hχ p p.2) a b r).measurable
  have hsmall (x : MaskPoint s) (hx : maskKernel s ψ χ a b r x ≠ 0) :
      maskArgs r x.1 x.2 ∈ closedBall (0:ℝ × ℝ) δ := by
    have hz := maskArgs_small hr' x.1 (maskWeight_support (hψ x.1 x.1.2)
      (hχ x.1 x.1.2) a b r (z := x.2) hx)
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact max_le (hz.1.trans (by linarith)) (hz.2.trans (by linarith))
  have hW := (spWindow_compact 1 1).measurableSet
  obtain ⟨hw₀,hw₁⟩ := spWindow_haar 1 one_pos
  have ha := weighted_scalar_lift Measure.haar Measure.addHaar hq.measurable
    (matrix_window_meas _) (matrix_window_meas _) hW hw₀ hw₁
    (modeMatrix_cont e).measurable hK hf
    (fun A hA x hx => ⟨(hw A hA _ (hsmall x hx)).1,(hw A hA _ (hsmall x hx)).2.2⟩)
    (hscalar.shrink (closedBall_subset_closedBall hd))
  rw [← local_mass_support hW hsupport]
  refine le_trans ?_ (h _ _ ha)
  refine le_trans (lintegral_mono' (Measure.restrict_le_self) le_rfl) ?_
  apply lintegral_mono
  intro y
  dsimp only
  suffices localScalarTranslationDot (maskMeasure s) (maskMap s (modeSurface e) r)
      (maskKernel s ψ χ a b r) f y =
      localScalarTranslationDot (maskMeasure s) (q ∘ maskMap s (modeMatrix e) r)
      (maskKernel s ψ χ a b r) f y by rw [this]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : maskKernel s ψ χ a b r x = 0
  · simp [hx]
  have he := (hw 1 (mem_closedBall_self hδ.le) _ (hsmall x hx)).2.1
  simp only [Function.comp_apply,maskMap,he]

#print axioms matrix_mask_lift
end MatrixStreet
end Flandrin.Graph
