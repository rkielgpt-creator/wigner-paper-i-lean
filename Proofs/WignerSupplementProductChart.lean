module
public import WignerSupplementProductGermCanonical
public import WignerSupplementAnalyticChartSubgroup

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Supplement Lemma 5.1 with a local unitary action. The identity chart
is the only Lie group datum. The proof takes place in an open subgroup
containing the chart and returns both the half-curve and the original
integrals in the ambient group. -/
theorem supplement51_product_chart_local_unitary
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
  obtain ⟨S,ho,hs,hcount⟩ := paper_chart_open_subgroup C
  obtain ⟨B,hc,hd⟩ := paper_subgroup_chart C S ho
  let V : Set S := Subtype.val ⁻¹' U
  have hV : V ∈ 𝓝 (1:S) := continuous_subtypeVal.continuousAt.preimage_mem_nhds hU
  let ρ (x : S) := π x
  have hρ (v : H) : ContinuousOn (fun x : S => ρ x v) V :=
    (hπ v).comp continuous_subtypeVal.continuousOn (fun _ hx => hx)
  let X (t : ℝ) := paperSubgroupPoint S (g₁ t)
  let Z (t : ℝ) := paperSubgroupPoint S (g₂ t)
  obtain ⟨Y,hY,R,hR,hSq,hBox,hEst⟩ := supplement51_product_germ_local_unitary_canonical B
    V hV ρ (fun x hx y hy hxy => hmul x hx y hy hxy) hρ X Z
    (paper_curve_germ_subgroup C S hs B hc hd g₁ h₁)
    (paper_curve_germ_subgroup C S hs B hc hd g₂ h₂) D hD
  let W (t : ℝ) : G := Y t
  have hW : PaperAnalyticGroupCurveDot C W := by
    refine ⟨congrArg Subtype.val hY.identity,continuous_subtypeVal.comp hY.continuous,?_⟩
    exact hY.analytic.congr (Eventually.of_forall (fun t => hc (Y t)))
  obtain ⟨L,hL,hboth⟩ := Metric.mem_nhds_iff.mp (h₁.chartLocal.and h₂.chartLocal)
  let r₀ := min R (L/4)
  have hr₀ : 0 < r₀ := lt_min hR (by positivity)
  have hrR : r₀ ≤ R := min_le_left _ _
  have hmem (t : ℝ) (ht : |t| ≤ 2*r₀) : g₁ t ∈ S ∧ g₂ t ∈ S := by
    have ht' : t ∈ Metric.ball (0:ℝ) L := by
      rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
      linarith [show r₀ ≤ L/4 from min_le_right _ _]
    exact ⟨hs (hboth ht').1,hs (hboth ht').2⟩
  have hX (t : ℝ) (ht : |t| ≤ 2*r₀) : ((X t : S) : G) = g₁ t :=
    paperSubgroupPoint_coe S (hmem t ht).1
  refine ⟨W,hW,r₀,hr₀,?_,?_,?_⟩
  · intro t ht
    exact (congrArg Subtype.val (hSq t (by linarith))).trans
      (paperSubgroupPoint_coe S (hmem t ht).2)
  · intro p hx hy
    change W p.2 * g₁ p.1 * W p.2 ∈ U
    rw [← hX p.1 hx]
    exact hBox p (by linarith) (by linarith)
  intro J A hA
  obtain ⟨M,hM,hBound⟩ := hEst J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b v
  have hInt := hBound r hr (hrr.trans hrR) s ψ χ hψ hχ a b v
  have he : (fun p : ℝ × ℝ => paperOriginalArrayKernelDot s r a b ψ χ p •
      (A p • ρ (Y p.2 * X p.1 * Y p.2) v)) =
      (fun p => paperOriginalArrayKernelDot s r a b ψ χ p •
        (A p • π (W p.2 * g₁ p.1 * W p.2) v)) := by
    funext p
    by_cases hz : paperOriginalArrayKernelDot s r a b ψ χ p = 0
    · simp only [hz,zero_smul]
    have hp := paperOriginalArrayKernel_support_dot s r a b (paperDyadicBudgetDot J) hr ψ χ
      (fun i hi => (hψ i hi).localBump) (fun i hi => (hχ i hi).localBump) hz
    rw [← hX p.1 (by linarith [hp.1])]
    rfl
  rw [he] at hInt
  exact hInt

#check supplement51_product_chart_local_unitary
#print axioms supplement51_product_chart_local_unitary

/-- Supplement Lemma 5.1 for a strongly continuous unitary representation.
The radius and analytic half-curve precede the choice of smooth amplitude,
derivative bounds, finite dyadic selection and character. -/
theorem supplement51_product_chart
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
  obtain ⟨Y,hY,r₀,hr₀,hSq,_,h⟩ := supplement51_product_chart_local_unitary C
    Set.univ univ_mem π (fun x _ y _ _ => hmul x y)
    (fun v => (hπ v).continuousOn) g₁ g₂ h₁ h₂ 1 zero_lt_one
  exact ⟨Y,hY,r₀,hr₀,hSq,fun J A hA => h J A hA.contDiffOn⟩

#check supplement51_product_chart
#print axioms supplement51_product_chart
end Wigner.SupplementPV
