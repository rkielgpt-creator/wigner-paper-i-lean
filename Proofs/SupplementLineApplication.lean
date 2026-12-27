module
public import SupplementLineTransfer

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ X]

/-- The remaining compact-parametric scalar estimate may use the unit
amplitude, with one choice of windows for the whole compact family. -/
def PaperUnitLineScalarPrinciple (C : PaperLocalAnalyticGroupChartDot G E)
    (μ : Measure G) (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] : Prop :=
  μ.IsHaarMeasure → ∀ (K : Set X) (g : X → ℝ → G), IsCompact K →
    PaperAnalyticGroupFamilyDot C K g →
    ∃ S T : Set G, PaperHaarWindowsDot μ S T ∧
      GeneralLineScalarInputDot μ S T K g (fun _ _ => 1)

/-- One-parameter part of Supplement Lemma 5.1 from the unweighted
analytic scalar bound. The operator includes the original smooth
amplitude and the arbitrary real character. -/
theorem paper_analytic_line_from_unit
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (hScalar : PaperUnitLineScalarPrinciple C μ X)
    (π : G → H ≃ₗᵢ[ℂ] H) (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v))
    (K : Set X) (hK : IsCompact K) (g : X → ℝ → G) (A : X → ℝ → ℂ)
    (hg : PaperAnalyticGroupFamilyDot C K g)
    (hA : ∀ u ∈ K, ContDiffAt ℝ ∞ (Function.uncurry A) (u,0)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ u ∈ K, ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ),
      (∀ j ∈ s, PaperDyadicBumpDot J (ψ j)) →
      ∀ (a : ℝ) (v : H),
      Integrable (fun t => generalLineProfileDot r s ψ a (A u) t • π (g u t) v) volume ∧
      ‖representationIntegralDot volume π (g u)
        (generalLineProfileDot r s ψ a (A u)) v‖ ≤ M*‖v‖ := by
  obtain ⟨S,T,hST,h⟩ := hScalar hμ K g hK hg
  exact paper_line_from_unweighted_scalar μ S T hST π hmul hπ K hK g A
    (fun u hu => (hg.continuous u hu).measurable) hA h

#print axioms PaperUnitLineScalarPrinciple
#print axioms paper_analytic_line_from_unit

end Wigner.SupplementPV
