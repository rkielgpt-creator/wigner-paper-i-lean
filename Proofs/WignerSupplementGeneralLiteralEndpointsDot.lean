module
public import WignerSupplementGeneralOriginalNormalizationDot
public import WignerSupplementGeneralAnalyticComparisonDot

@[expose] public section

/-! Final literal unnormalized endpoints of the general transfer
package. Each statement is explicitly conditional on the general
scalar analytic singular-Radon estimate; the finite operator
itself is constructed with genuine integral values. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set Filter Metric Matrix
open scoped Matrix.Norms.Operator ContDiff Topology

theorem general_physical_original_dyadic_operator_bound_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hpq : GeneralSpScalarInputDot P Q) (hqp : GeneralSpScalarInputDot Q P) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          (∀ u, Integrable (fun p : ℝ × ℝ =>
            paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) volume ∧
            F u = ∫ p : ℝ × ℝ,
              paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) ∧
          ‖F‖ ≤ M := by
  obtain ⟨r₁,hr₁,h⟩ := general_physical_dyadic_operator_bound_dot hd hp hq hpq hqp
  obtain ⟨U,hU,he⟩ := physical_extension hd hp.isHermitian.isSymm hq.isHermitian.isSymm
  obtain ⟨R,hR,hExt⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp he
  refine ⟨min r₁ (R/2),by positivity,?_⟩
  intro J A hA
  obtain ⟨M,hM,h'⟩ := h J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b
  obtain ⟨F,hF,hFnorm⟩ := h' r hr (hrr.trans (min_le_left _ _)) s ψ χ hψ hχ a b
  refine ⟨F,?_,hFnorm⟩
  intro u
  let f := fun p : ℝ × ℝ => A p • localPhysical P Q p u
  let f' := fun p : ℝ × ℝ => A p • U p.1 p.2 u
  have hfc : Continuous f' := hA.continuous.smul (hU u)
  have he' (p : ℝ × ℝ) (hx : |p.1| ≤ 2*r) (hy : |p.2| ≤ 2*r) : f' p = f p := by
    have hh : p ∈ closedBall (0:ℝ × ℝ) R := by
      rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
      have hrR := hrr.trans (min_le_right r₁ (R/2))
      exact (max_le hx hy).trans (by linarith)
    dsimp [f,f']
    have hloc := hExt hh
    unfold Function.uncurry at hloc
    rw [hloc]
    rfl
  have hh := paperArrayOriginalNormalization_on_dot f' f hfc s r a b (paperDyadicBudgetDot J) hr
    ψ χ (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump) he'
  exact ⟨hh.1,(hF u).trans hh.2⟩

/-- A single general scalar principle on the actual symplectic
group gives both coordinate orders and the literal Supplement
Lemma 5.2 operator statement. The principle remains a hypothesis. -/
theorem general_physical_original_from_scalar_principle_dot {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hScalar : GeneralSymplecticProductScalarPrincipleDot d) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
        ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          (∀ u, Integrable (fun p : ℝ × ℝ =>
            paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) volume ∧
            F u = ∫ p : ℝ × ℝ,
              paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) ∧
          ‖F‖ ≤ M :=
  general_physical_original_dyadic_operator_bound_dot hd hp hq
    (general_sp_scalar_of_analytic_product_dot P Q hp.isHermitian.isSymm hq.isHermitian.isSymm hScalar)
    (general_sp_scalar_of_analytic_product_dot Q P hq.isHermitian.isSymm hp.isHermitian.isSymm hScalar)

#print axioms general_physical_original_dyadic_operator_bound_dot
#print axioms general_physical_original_from_scalar_principle_dot
end Flandrin.Graph

namespace Wigner.SupplementPV
open Flandrin.Graph MeasureTheory Set
open scoped ContDiff
variable {G H : Type*} [TopologicalSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] [Mul G] [Nonempty G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem general_orbit_original_weighted_norm_dot
    (μ : Measure G) (S T S' T' : Set G)
    (hS : MeasurableSet S) (hT : MeasurableSet T) (hS' : MeasurableSet S') (hT' : MeasurableSet T')
    (hS₀ : μ S ≠ 0) (hSfin : μ S ≠ (⊤ : ENNReal)) (hTfin : μ T ≠ (⊤ : ENNReal))
    (hS'₀ : μ S' ≠ 0) (hS'fin : μ S' ≠ (⊤ : ENNReal)) (hT'fin : μ T' ≠ (⊤ : ENNReal))
    (π : G → H ≃ₗᵢ[ℂ] H) (g : ℝ × ℝ → G)
    (hmul : ∀ h k v, π (h*k) v = π h (π k v))
    (hπ : ∀ v, Continuous (fun h => π h v)) (hg : Continuous g)
    (hscalar : GeneralOrderedProductScalarInputDot μ S T g)
    (hscalar' : GeneralOrderedProductScalarInputDot μ S' T' (g ∘ Prod.swap)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ J : ℕ → ℝ, ∀ A : ℝ × ℝ → ℂ, ContDiff ℝ ∞ A →
      ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
      (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
      (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
      ∀ (a b : ℝ) (u : H),
      Integrable (fun p : ℝ × ℝ =>
        paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)) volume ∧
      ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • (A p • π (g p) u)‖ ≤ M*‖u‖ := by
  obtain ⟨r₀,hr₀,h⟩ := general_orbit_weighted_norm_dot μ S T S' T' hS hT hS' hT'
    hS₀ hSfin hTfin hS'₀ hS'fin hT'fin π g hmul hπ hg hscalar hscalar'
  refine ⟨r₀,hr₀,?_⟩
  intro J A hA
  obtain ⟨M,hM,h'⟩ := h J A hA
  refine ⟨M,hM,?_⟩
  intro r hr hrr s ψ χ hψ hχ a b u
  let f := fun p : ℝ × ℝ => A p • π (g p) u
  have hf : Continuous f := hA.continuous.smul ((hπ u).comp hg)
  obtain ⟨hi,he⟩ := paperArrayOriginalNormalization_dot f hf s r a b (paperDyadicBudgetDot J)
    hr ψ χ (fun p hp => (hψ p hp).localBump) (fun p hp => (hχ p hp).localBump)
  refine ⟨hi,?_⟩
  change ‖∫ p : ℝ × ℝ, paperOriginalArrayKernelDot s r a b ψ χ p • f p‖ ≤ _
  rw [←he]
  exact h' r hr hrr s ψ χ hψ hχ a b u

#print axioms general_orbit_original_weighted_norm_dot
end Wigner.SupplementPV
