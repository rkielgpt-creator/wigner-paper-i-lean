module
public import WignerSupplementSymplecticProduct

@[expose] public section
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set Matrix
open scoped ContDiff Matrix.Norms.Operator

/-- Supplement 5.2 from the analytic product assertion of Supplement 5.1.
The same scalar theorem supplies both ordered Cayley comparisons. -/
theorem physical_original_of_groupProduct {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hScalar : GeneralAnalyticGroupProductScalarPrincipleDot (spAnalyticChart d) Measure.haar) :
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
  obtain ⟨hpq,hqp⟩ :=
    both_sp_comparisons_of_groupProduct hp.isHermitian.isSymm hq.isHermitian.isSymm hScalar
  exact general_physical_original_dyadic_operator_bound_dot hd hp hq hpq hqp

/-- Local smooth amplitudes use only the scalar assertion of Supplement 5.1. -/
theorem physical_local_amplitude_of_groupProduct {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
    (hScalar : GeneralAnalyticGroupProductScalarPrincipleDot (spAnalyticChart d) Measure.haar)
    (A : ℝ × ℝ → ℂ) (R : ℝ) (hR : 0 < R)
    (hA : ContDiffOn ℝ ∞ A (Metric.ball (0:ℝ × ℝ) R)) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ J : ℕ → ℝ, ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
        ∀ (s : Finset MaskIndex) (ψ χ : MaskIndex → ℝ → ℂ),
        (∀ p ∈ s, PaperDyadicBumpDot J (ψ p)) →
        (∀ p ∈ s, PaperDyadicBumpDot J (χ p)) →
        ∀ a b : ℝ, ∃ F : PhysicalH d →L[ℂ] PhysicalH d,
          (∀ u, Integrable (fun p : ℝ × ℝ =>
            paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) volume ∧
            F u = ∫ p : ℝ × ℝ,
              paperOriginalArrayKernelDot s r a b ψ χ p • (A p • localPhysical P Q p u)) ∧
          ‖F‖ ≤ M :=
  general_physical_original_local_amplitude_dot hd hp hq
    (spProductScalar_of_groupProduct hScalar) A R hR hA

#print axioms physical_original_of_groupProduct
#print axioms physical_local_amplitude_of_groupProduct
end Flandrin.Graph
