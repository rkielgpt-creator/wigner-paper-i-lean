module
public import WignerSupplementLocalUnitaryLineTransfer
public import WignerSupplementAnalyticFamilyGerm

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

/-- The original integrands agree everywhere for any sufficiently small
mask. The amplitude and the unitary field may be arbitrary off the germ. -/
theorem lineGerm_mask_eq {Y L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L]
    (π : Y → L ≃ₗᵢ[ℂ] L) (f g : ℝ → Y) (A : ℝ → ℂ) {R : ℝ}
    (he : ∀ t, |t| ≤ R → f t = g t) (r : ℝ) (hr : 0 < r) (hrR : 2*r ≤ R)
    (s : Finset ℕ) (ψ : ℕ → ℝ → ℂ) {J : ℕ → ℝ} (hψ : ∀ j ∈ s, PaperDyadicBumpDot J (ψ j))
    (a : ℝ) (v : L) :
    (fun t => generalLineProfileDot r s ψ a A t • π (f t) v) =
      (fun t => generalLineProfileDot r s ψ a A t • π (g t) v) := by
  funext t
  by_cases hz : generalLineProfileDot r s ψ a A t = 0
  · simp [hz]
  rw [he t ((generalLineProfile_support_dot r hr s ψ hψ a A hz).trans hrR)]

/-- The compact-family transfer with both the curves and the representation
specified only locally. The choice of radius works for every dyadic mask. -/
theorem paper_analytic_line_germ_of_unit
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
    (hScalar : PaperUnitLineScalarPrinciple C μ X)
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
  obtain ⟨g',R,hR,hg',he⟩ := paperAnalyticGroupFamilyGerm_extend C K hK g hg
  obtain ⟨r₁,hr₁,hU',h⟩ := paper_analytic_line_with_local_unitary C μ hμ hScalar
    U hU π hmul hπ K hK g' A hg' hA
  let r₀ := min r₁ (R/2)
  have h₀ : 0 < r₀ := lt_min hr₁ (by positivity)
  have h₁ : r₀ ≤ r₁ := min_le_left _ _
  have h₂ : 2*r₀ ≤ R := by linarith [show r₀ ≤ R/2 from min_le_right _ _]
  refine ⟨r₀,h₀,?_,?_⟩
  · intro u hu t ht
    rw [← he u t (ht.trans h₂)]
    exact hU' u hu t (by linarith)
  intro J
  obtain ⟨M,hM,hM'⟩ := h J
  refine ⟨M,hM,?_⟩
  intro u hu r hr hrr s ψ hψ a v
  have hInt := hM' u hu r hr (hrr.trans h₁) s ψ hψ a v
  unfold representationIntegralDot at hInt ⊢
  rw [lineGerm_mask_eq π (g' u) (g u) (A u) (he u) r hr (by linarith) s ψ hψ a v] at hInt
  exact hInt

#check lineGerm_mask_eq
#print axioms lineGerm_mask_eq
#check paper_analytic_line_germ_of_unit
#print axioms paper_analytic_line_germ_of_unit
end Wigner.SupplementPV
