module
public import WignerSupplementLocalUnitaryOriginal
public import WignerSupplementAnalyticGroupGerm

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Supplement Lemma 5.1 for two analytic germs and a local unitary action.
The half-curve squares to the original second curve on the full support
interval. Both original curves can have arbitrary values away from zero. -/
theorem supplement51_product_germ_local_unitary
    (C : PaperLocalAnalyticGroupChartDot G E) (μ : Measure G) (hμ : μ.IsHaarMeasure)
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
  obtain ⟨X,R₁,hR₁,hX,e₁⟩ := paperAnalyticGroupCurveGerm_extend C g₁ h₁
  obtain ⟨Z,R₂,hR₂,hZ,e₂⟩ := paperAnalyticGroupCurveGerm_extend C g₂ h₂
  obtain ⟨Y,hY,R,hR,hSq,hBox,hEst⟩ :=
    supplement51_product_local_unitary C μ hμ U hU π hmul hπ X Z hX hZ D hD
  let r₀ := min R (min (R₁/2) (min (R₂/2) (D/4)))
  have hr₀ : 0 < r₀ := by unfold r₀; positivity
  have hrR : r₀ ≤ R := min_le_left _ _
  have hMin := le_min_iff.mp (show r₀ ≤ min (R₁/2) (min (R₂/2) (D/4)) from min_le_right _ _)
  have h₁' (t : ℝ) (ht : |t| ≤ 2*r₀) : X t = g₁ t :=
    e₁ t (by linarith [hMin.1])
  have h₂' (t : ℝ) (ht : |t| ≤ 2*r₀) : Z t = g₂ t :=
    e₂ t (by linarith [(le_min_iff.mp hMin.2).1])
  refine ⟨Y,hY,r₀,hr₀,?_,?_,?_⟩
  · intro t ht
    exact (hSq t (by linarith)).trans (h₂' t ht)
  · intro p hx hy
    change Y p.2 * g₁ p.1 * Y p.2 ∈ U
    rw [← h₁' p.1 hx]
    exact hBox p (by linarith) (by linarith)
  intro J A hA
  obtain ⟨M,hM,hBound⟩ := hEst J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b v
  have hInt := hBound r hr (hrr.trans hrR) s ψ χ hψ hχ a b v
  have he : (fun p : ℝ × ℝ => paperOriginalArrayKernelDot s r a b ψ χ p •
      (A p • π (Y p.2 * X p.1 * Y p.2) v)) =
      (fun p => paperOriginalArrayKernelDot s r a b ψ χ p •
        (A p • π (Y p.2 * g₁ p.1 * Y p.2) v)) := by
    funext p
    by_cases hz : paperOriginalArrayKernelDot s r a b ψ χ p = 0
    · simp only [hz,zero_smul]
    have hp := paperOriginalArrayKernel_support_dot s r a b (paperDyadicBudgetDot J) hr ψ χ
      (fun i hi => (hψ i hi).localBump) (fun i hi => (hχ i hi).localBump) hz
    rw [h₁' p.1 (by linarith [hp.1])]
  rw [he] at hInt
  exact hInt

#check supplement51_product_germ_local_unitary
#print axioms supplement51_product_germ_local_unitary
end Wigner.SupplementPV
