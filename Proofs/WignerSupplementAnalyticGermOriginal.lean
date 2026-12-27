module
public import WignerSupplementAnalyticGermTransfer
public import WignerSupplementLocalUnitaryLineOriginal

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph Wigner.Supplement51.Parametric
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ X]

/-- Supplement Lemma 5.1 for the compact analytic line family and a
strongly continuous unitary representation defined near the identity. -/
theorem supplement51_line_germ_local_unitary
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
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
      ∀ (a : ℝ) (v : H),
      Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  exact paper_analytic_line_germ_of_unit C μ hμ
    (oneParamGenericActualLine_unitScalar_fromChart_dot C μ) U hU π hmul hπ K hK g A hg hA

#check supplement51_line_germ_local_unitary
#print axioms supplement51_line_germ_local_unitary
/-- The compact-family assertion of Supplement Lemma 5.1 for a global
unitary representation. Only the original group germs enter the estimate. -/
theorem supplement51_line_germ_with_haar
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyGerm C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  obtain ⟨r₀,hr₀,_,h⟩ := supplement51_line_germ_local_unitary C μ hμ
    Set.univ univ_mem π (fun x _ y _ _ => hmul x y)
    (fun v => (hπ v).continuousOn) K hK g A hg hA
  exact ⟨r₀,hr₀,h⟩

#check supplement51_line_germ_with_haar
#print axioms supplement51_line_germ_with_haar
end Wigner.SupplementPV
