module
public import SupplementHalfCurveExistence

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Supplement Lemma 5.1, two-parameter transfer with both original
curves given. The square root and uniform choice of radius are proved
here. The scalar Radon-transform hypothesis remains explicit. -/
theorem paper_symmetric_product_with_half
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (hScalar : GeneralAnalyticGroupProductScalarPrincipleDot C μ)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (g₁ g₂ : ℝ → G) (h₁ : PaperAnalyticGroupCurveDot C g₁)
    (h₂ : PaperAnalyticGroupCurveDot C g₂) :
    ∃ Y : ℝ → G, PaperAnalyticGroupCurveDot C Y ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ t, |t| ≤ 2*r₀ → Y t * Y t = g₂ t) ∧
      let g := fun p : ℝ × ℝ => Y p.2 * g₁ p.1 * Y p.2
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ × ℝ =>
        paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖ ≤ M*‖u‖ := by
  obtain ⟨Y,hY,R,hR,hSq⟩ := paper_curve_half C g₂ h₂
  obtain ⟨r₁,hr₁,h⟩ := general_analytic_symmetric_product_unitary_dot
    C μ hμ hScalar π hmul hπ g₁ Y h₁ hY
  refine ⟨Y,hY,min r₁ (R/2),by positivity,?_,?_⟩
  · intro t ht
    apply hSq t
    linarith [min_le_right r₁ (R/2)]
  · intro g J A hA
    obtain ⟨M,hM,hb⟩ := h J A hA
    exact ⟨M,hM,fun r hr hr' => hb r hr (hr'.trans (min_le_left _ _))⟩

#print axioms paper_symmetric_product_with_half

end Wigner.SupplementPV
