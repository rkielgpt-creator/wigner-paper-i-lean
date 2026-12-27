module
public import WignerSupplementLocalUnitaryProduct
public import WignerSupplementActualIntrinsicChartTopologyProductScalarDot

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph Wigner.Supplement51.Parametric
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Supplement Lemma 5.1 with the local representation law used in its proof.
The amplitude needs to be smooth on the prescribed ball only. The scale bound
is uniform over finite masks, bump budgets and real character parameters. -/
theorem supplement51_product_local_unitary
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (U : Set G) (hU : U ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U)
    (g₁ g₂ : ℝ → G) (h₁ : PaperAnalyticGroupCurveDot C g₁)
    (h₂ : PaperAnalyticGroupCurveDot C g₂) (D : ℝ) (hD : 0 < D) :
    ∃ Y : ℝ → G, PaperAnalyticGroupCurveDot C Y ∧
      ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ t, |t| ≤ 2*r₀ → Y t * Y t = g₂ t) ∧
      let g := fun p : ℝ × ℝ => Y p.2 * g₁ p.1 * Y p.2
      (∀ p : ℝ × ℝ, |p.1| ≤ 2*r₀ → |p.2| ≤ 2*r₀ → g p ∈ U) ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiffOn ℝ ∞ A (Metric.ball 0 D) →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ × ℝ =>
        paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖ ≤ M*‖u‖ := by
  let : T2Space G := paperLocalAnalyticGroupChart_t2Space_dot C
  let : LocallyCompactSpace G := paperLocalAnalyticGroupChart_locallyCompactSpace_dot C
  exact paper_symmetric_product_with_local_unitary C μ hμ
    (intrinsicActualGeneralGroupProductScalar_fromChart_dot C μ)
    U hU π hmul hπ g₁ g₂ h₁ h₂ D hD

#print axioms supplement51_product_local_unitary
end Wigner.SupplementPV
