module
public import SupplementHalfCurveApplication
public import WignerSupplementActualIntrinsicChartTopologyProductScalarDot

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Supplement Lemma 5.1 for two analytic curves, including the
construction of the half curve on a common neighborhood. -/
theorem supplement51_product_original
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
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
  exact paper_symmetric_product_with_half C μ hμ
    (Wigner.Supplement51.Parametric.intrinsicActualGeneralGroupProductScalar_fromChart_dot C μ)
    π hmul hπ g₁ g₂ h₁ h₂

#print axioms supplement51_product_original

end Wigner.SupplementPV
