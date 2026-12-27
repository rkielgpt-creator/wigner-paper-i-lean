module
public import WignerSupplementLineChart
public import WignerSupplementProductChartOperator

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph Wigner.Supplement51.Parametric
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [FiniteDimensional ℝ X]

/-- Supplement Lemma 5.1 for a compact family of analytic germs and
a local unitary representation, in operator norm. -/
theorem supplement51_line_chart_local_unitary_operator
    (C : PaperLocalAnalyticGroupChartDot G E)
    (U : Set G) (hU : U ∈ 𝓝 (1:G)) (π : G → H ≃ₗᵢ[ℂ] H)
    (hmul : ∀ x ∈ U, ∀ y ∈ U, x*y ∈ U → ∀ v, π (x*y) v = π x (π y v))
    (hπ : ∀ v, ContinuousOn (fun h => π h v) U)
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyGerm C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ (∀ u ∈ K, ∀ t, |t| ≤ 2*r₀ → g u t ∈ U) ∧
      ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ a : ℝ, ∃ T : H →L[ℂ] H,
        (∀ v, Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
          T v = ∫ t : ℝ, generalLineProfileDot r s ψ a (A u) t • π (g u t) v) ∧
        ‖T‖ ≤ M := by
  obtain ⟨r₀,hr₀,hU',h⟩ := supplement51_line_chart_local_unitary
    C U hU π hmul hπ K hK g A hg hA
  refine ⟨r₀,hr₀,hU',?_⟩
  intro J
  obtain ⟨M,hM,hBound⟩ := h J
  refine ⟨M,hM,?_⟩
  intro u hu r hr hrr s ψ hψ a
  exact supplement51_orbit_operator volume π (g u) (generalLineProfileDot r s ψ a (A u))
    hM (hBound u hu r hr hrr s ψ hψ a)

#check supplement51_line_chart_local_unitary_operator
#print axioms supplement51_line_chart_local_unitary_operator

/-- Supplement Lemma 5.1 for a compact family of analytic germs and
a strongly continuous unitary representation, in operator norm. -/
theorem supplement51_line_chart_operator
    (C : PaperLocalAnalyticGroupChartDot G E)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyGerm C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ a : ℝ, ∃ T : H →L[ℂ] H,
        (∀ v, Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
          T v = ∫ t : ℝ, generalLineProfileDot r s ψ a (A u) t • π (g u t) v) ∧
        ‖T‖ ≤ M := by
  obtain ⟨r₀,hr₀,h⟩ := supplement51_line_chart C π hmul hπ K hK g A hg hA
  refine ⟨r₀,hr₀,?_⟩
  intro J
  obtain ⟨M,hM,hBound⟩ := h J
  refine ⟨M,hM,?_⟩
  intro u hu r hr hrr s ψ hψ a
  exact supplement51_orbit_operator volume π (g u) (generalLineProfileDot r s ψ a (A u))
    hM (hBound u hu r hr hrr s ψ hψ a)

#check supplement51_line_chart_operator
#print axioms supplement51_line_chart_operator

end Wigner.SupplementPV
