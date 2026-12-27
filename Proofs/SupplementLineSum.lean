module
public import SupplementLinePiece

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

omit [Group G] [IsTopologicalGroup G] [CompleteSpace H] in
/-- Uniform control of the nonconstant part over arbitrary finite sets
of scales. The estimate is independent of the modulation parameter. -/
theorem paper_line_remainder_sum (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ → G)
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Measurable g)
    {R D r : ℝ} (hD : 0 ≤ D) (hr : 0 < r) (hrR : 2*r ≤ R)
    (B : ℝ → ℂ) (hc : ContinuousOn B (Icc (-R) R))
    (hB : ∀ t : ℝ, |t| ≤ R → ‖B t‖ ≤ D*|t|)
    {J : ℕ → ℝ} (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ)
    (hψ : ∀ i ∈ s, PaperDyadicBumpDot J (ψ i)) (a : ℝ) (v : H) :
    ‖representationIntegralDot volume π g (generalLineProfileDot r s ψ a B) v‖ ≤
      R * (8 * D * paperDyadicBudgetDot J * ‖v‖) := by
  let F := fun i (t : ℝ) => generalLineProfileDot r {i} ψ a B t • π (g t) v
  have hi (i : ℕ) (h : i ∈ s) : Integrable (F i) volume := by
    have hi' : ∀ j ∈ ({i} : Finset ℕ), PaperDyadicBumpDot J (ψ j) := by
      intro j hj
      rw [Finset.mem_singleton.mp hj]
      exact hψ i h
    exact orbit_integrable π hπ hg (generalLineProfile_integrable_local_dot r R hr hrR
      {i} ψ hi' a B hc) v
  have he (t : ℝ) : generalLineProfileDot r s ψ a B t • π (g t) v = ∑ i ∈ s, F i t := by
    simp only [F,generalLineProfileDot,Finset.sum_singleton,Finset.mul_sum,
      Finset.sum_mul,Finset.sum_smul]
  unfold representationIntegralDot
  simp_rw [he]
  rw [integral_finsetSum s hi]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ i ∈ s, scale r i * (8 * D * paperDyadicBudgetDot J * ‖v‖) :=
      Finset.sum_le_sum (fun i h => paper_line_remainder_piece π g hD hr B
        (fun t ht => hB t (ht.trans hrR)) i ψ (hψ i h) a v)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      have hb := paperDyadicBudget_nonneg_dot J
      exact mul_le_mul_of_nonneg_right ((separatedDyadicScale_sum_dot hr.le s).trans hrR)
        (by positivity)

#print axioms paper_line_remainder_sum

end Wigner.SupplementPV
