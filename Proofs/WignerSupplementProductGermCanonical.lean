module
public import WignerSupplementProductGerm
public import WignerSupplementActualIntrinsicChartTopologyDot
public import Mathlib.MeasureTheory.Measure.Haar.Basic

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph Wigner.Supplement51.Parametric
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Supplement Lemma 5.1 for two analytic germs and a local unitary action.
The identity chart supplies the topological assumptions for Haar measure.
No choice of measure occurs in the hypotheses or conclusion. -/
theorem supplement51_product_germ_local_unitary_canonical
    (C : PaperLocalAnalyticGroupChartDot G E)
    (U : Set G) (hU : U ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U)
    (g₁ g₂ : ℝ → G) (h₁ : PaperAnalyticGroupCurveGerm C g₁)
    (h₂ : PaperAnalyticGroupCurveGerm C g₂) (D : ℝ) (hD : 0 < D) :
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
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : T2Space G := paperLocalAnalyticGroupChart_t2Space_dot C
  let : LocallyCompactSpace G := paperLocalAnalyticGroupChart_locallyCompactSpace_dot C
  exact supplement51_product_germ_local_unitary C Measure.haar inferInstance
    U hU π hmul hπ g₁ g₂ h₁ h₂ D hD

#check supplement51_product_germ_local_unitary_canonical
#print axioms supplement51_product_germ_local_unitary_canonical

/-- Supplement Lemma 5.1 for a strongly continuous unitary representation.
The radius and analytic half-curve precede the choice of smooth amplitude,
derivative bounds, finite dyadic selection and character. -/
theorem supplement51_product_germ
    (C : PaperLocalAnalyticGroupChartDot G E)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (g₁ g₂ : ℝ → G) (h₁ : PaperAnalyticGroupCurveGerm C g₁)
    (h₂ : PaperAnalyticGroupCurveGerm C g₂) :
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
  obtain ⟨Y,hY,r₀,hr₀,hSq,_,h⟩ := supplement51_product_germ_local_unitary_canonical C
    Set.univ univ_mem π (fun x _ y _ _ => hmul x y)
    (fun v => (hπ v).continuousOn) g₁ g₂ h₁ h₂ 1 zero_lt_one
  exact ⟨Y,hY,r₀,hr₀,hSq,fun J A hA => h J A hA.contDiffOn⟩

#check supplement51_product_germ
#print axioms supplement51_product_germ
end Wigner.SupplementPV
