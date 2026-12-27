module
public import WignerSupplementProductChart

@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open Set Filter Metric MeasureTheory Flandrin.Graph
open scoped ContDiff Topology

/-- A common bound on the integrals of the individual orbits gives a
bounded linear operator, retaining Bochner integrability for each vector. -/
theorem supplement51_orbit_operator
    {P G H : Type*} [MeasurableSpace P] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ν : Measure P) (π : G → H ≃ₗᵢ[ℂ] H) (g : P → G) (K : P → ℂ)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ v, Integrable (fun p => K p • π (g p) v) ν ∧
      ‖representationIntegralDot ν π g K v‖ ≤ M * ‖v‖) :
    ∃ T : H →L[ℂ] H, (∀ v, Integrable (fun p => K p • π (g p) v) ν ∧
      T v = representationIntegralDot ν π g K v) ∧ ‖T‖ ≤ M := by
  let L : H →ₗ[ℂ] H :=
    { toFun := representationIntegralDot ν π g K
      map_add' := by
        intro v w
        simp only [representationIntegralDot,map_add,smul_add]
        exact integral_add (h v).1 (h w).1
      map_smul' := by
        intro c v
        simp only [representationIntegralDot,map_smul,RingHom.id_apply]
        simp_rw [smul_comm (K _) c]
        exact integral_smul c _ }
  have hL (v : H) : ‖L v‖ ≤ M * ‖v‖ := (h v).2
  exact ⟨L.mkContinuous M hL,fun v => ⟨(h v).1,rfl⟩,L.mkContinuous_norm_le hM hL⟩

#check supplement51_orbit_operator
#print axioms supplement51_orbit_operator

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]


/-- The product integral in Supplement Lemma 5.1 as a bounded operator.
The same constant controls the operator norm for every admissible test. -/
theorem supplement51_product_chart_operator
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
      ∀ a b : ℝ, ∃ T : H →L[ℂ] H,
        (∀ u, Integrable (fun p : ℝ × ℝ =>
          paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
          T u = ∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) ∧
        ‖T‖ ≤ M := by
  obtain ⟨Y,hY,r₀,hr₀,hSq,hEst⟩ := supplement51_product_chart C π hmul hπ g₁ g₂ h₁ h₂
  refine ⟨Y,hY,r₀,hr₀,hSq,?_⟩
  intro g J A hA
  obtain ⟨M,hM,hBound⟩ := hEst J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b
  let K := fun p => paperOriginalArrayKernelDot s r a b ψ χ p * A p
  have h (v : H) : Integrable (fun p => K p • π (g p) v) volume ∧
      ‖representationIntegralDot volume π g K v‖ ≤ M * ‖v‖ := by
    simpa only [representationIntegralDot,K,g,mul_smul] using hBound r hr hrr s ψ χ hψ hχ a b v
  simpa only [representationIntegralDot,K,g,mul_smul] using
    supplement51_orbit_operator volume π g K hM h

#check supplement51_product_chart_operator
#print axioms supplement51_product_chart_operator

/-- The bounded product operator for a representation defined only on
an identity neighborhood and an amplitude smooth on a ball at zero.
The whole support box maps into the representation neighborhood. -/
theorem supplement51_product_chart_local_unitary_operator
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
      ∀ a b : ℝ, ∃ T : H →L[ℂ] H,
        (∀ u, Integrable (fun p : ℝ × ℝ =>
          paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
          T u = ∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) ∧
        ‖T‖ ≤ M := by
  obtain ⟨Y,hY,r₀,hr₀,hSq,hBox,hEst⟩ :=
    supplement51_product_chart_local_unitary C U hU π hmul hπ g₁ g₂ h₁ h₂ D hD
  refine ⟨Y,hY,r₀,hr₀,hSq,hBox,?_⟩
  intro J A hA
  let g := fun p : ℝ × ℝ => Y p.2 * g₁ p.1 * Y p.2
  obtain ⟨M,hM,hBound⟩ := hEst J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b
  let K := fun p => paperOriginalArrayKernelDot s r a b ψ χ p * A p
  have h (v : H) : Integrable (fun p => K p • π (g p) v) volume ∧
      ‖representationIntegralDot volume π g K v‖ ≤ M * ‖v‖ := by
    simpa only [representationIntegralDot,K,g,mul_smul] using hBound r hr hrr s ψ χ hψ hχ a b v
  simpa only [representationIntegralDot,K,g,mul_smul] using
    supplement51_orbit_operator volume π g K hM h

#check supplement51_product_chart_local_unitary_operator
#print axioms supplement51_product_chart_local_unitary_operator
end Wigner.SupplementPV
