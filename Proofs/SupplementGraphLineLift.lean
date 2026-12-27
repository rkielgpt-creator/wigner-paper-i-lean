module
public import SupplementGraphLineLocalize

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

set_option maxHeartbeats 600000 in
theorem line_matrix_lift (d : ℕ) (e L : ℝ) {ρ : ℝ} (hr : 0 < ρ) :
    ∃ v C : ℝ, 0 < v ∧ 0 ≤ C ∧
      ∀ u ∈ sphere (0:ℝ × ℝ) 1, ∀ κ : ℝ → ℂ,
      let K := stripKernel (shearAxis d e) (shearAxis d (-e)) u κ
      Measurable K → (∀ x : ℝ, K x ≠ 0 → |x| ≤ v) →
      LineScalar Measure.addHaar (closedBall (1:M) ρ) (closedBall (1:M) ρ) (modeLift e u) K L →
      ∀ α β : ℝ, 0 < β → StripScalar (shearAxis d e) (shearAxis d (-e)) u κ α β C := by
  obtain ⟨q,δ,hq,hδ,hd,hw⟩ := line_projection_windows d hr
  obtain ⟨v,hv,ht⟩ := modeLift_small e hδ
  obtain ⟨h₁,h₂⟩ := line_window_mass q hq hδ
  have h₃ := (line_window_mass q hq hr).2
  have h₄ : ENNReal.ofReal (L^2)+1 ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,ENNReal.one_ne_top⟩
  obtain ⟨C,hC,h⟩ := absorb_window h₁ h₂ (ENNReal.mul_ne_top h₄ h₃)
  refine ⟨v,C,hv,hC,?_⟩
  intro u hu κ K hK hsmall hscalar α β hβ f hf hsupport _
  obtain ⟨g,hg,he⟩ := modeLift_extension e (sphere_ne_zero hu) hv
    (fun y hy => (ht u hu y hy).1)
  have h₅ (y : ℝ) (hy : K y ≠ 0) :
      g y ∈ closedBall (1:M) δ ∧ (g y).det = 1 := by
    obtain ⟨hi,hz⟩ := ht u hu y (hsmall y hy)
    rw [he y (hsmall y hy)]
    exact ⟨hz,modeLift_det (sphere_ne_zero hu) hi⟩
  have hW := (spWindow_compact d β).measurableSet
  obtain ⟨hw₀,hw₁⟩ := spWindow_haar d hβ
  have ha := line_scalar_lift Measure.haar Measure.addHaar hq.measurable
    (matrix_window_meas _) (matrix_window_meas _) hW hw₀ hw₁ hg hK hf
    (fun A hA x hx => ⟨(hw A hA _ (h₅ x hx).1 (h₅ x hx).2).1,
      (hw A hA _ (h₅ x hx).1 (h₅ x hx).2).2.2⟩)
    (hscalar.localize hd (fun x hx => he x (hsmall x hx)))
  rw [← local_mass_support hW hsupport]
  refine le_trans ?_ (h _ _ ha)
  refine le_trans (lintegral_mono' (Measure.restrict_le_self) le_rfl) ?_
  apply lintegral_mono
  intro y
  dsimp only
  suffices localScalarTranslationDot volume (stripGroup (shearAxis d e) (shearAxis d (-e)) u)
      K f y = localScalarTranslationDot volume (q ∘ g) K f y by rw [this]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : K x = 0
  · simp [hx]
  have hqg := (hw 1 (mem_closedBall_self hδ.le) _ (h₅ x hx).1 (h₅ x hx).2).2.1
  rw [Function.comp_apply,hqg,he x (hsmall x hx),
    modeLift_repeat d _ (sphere_ne_zero hu) (ht u hu x (hsmall x hx)).1]
  rfl

#print axioms line_matrix_lift
end MatrixStreet
end Flandrin.Graph
