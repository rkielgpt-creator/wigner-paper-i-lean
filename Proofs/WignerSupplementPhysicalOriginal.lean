module
public import WignerSupplementPhysicalFromProduct
public import WignerSupplementProductOriginal

@[expose] public section
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV MeasureTheory Set Matrix
open scoped ContDiff Matrix.Norms.Operator

open Wigner.Supplement51.Parametric

theorem symplectic_product_scalar (d : ℕ) :
    GeneralSymplecticProductScalarPrincipleDot d :=
  spProductScalar_of_groupProduct
    (intrinsicActualGeneralGroupProductScalar_fromChart_dot (spAnalyticChart d) Measure.haar)

theorem both_sp_comparisons {d : ℕ} {P Q : Mat d} (hp : P.IsSymm) (hq : Q.IsSymm) :
    GeneralSpScalarInputDot P Q ∧ GeneralSpScalarInputDot Q P :=
  both_sp_comparisons_of_groupProduct hp hq
    (intrinsicActualGeneralGroupProductScalar_fromChart_dot (spAnalyticChart d) Measure.haar)

/-- Supplement 5.2 for arbitrary positive definite matrices and a smooth amplitude. -/
theorem supplement52_physical_original {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef) :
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
  general_physical_original_from_scalar_principle_dot hd hp hq (symplectic_product_scalar d)

/-- The amplitude may be smooth only near the origin. -/
theorem supplement52_physical_local_amplitude {d : ℕ} {P Q : Mat d}
    (hd : 0 < d) (hp : P.PosDef) (hq : Q.PosDef)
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
  general_physical_original_local_amplitude_dot hd hp hq (symplectic_product_scalar d) A R hR hA

#print axioms symplectic_product_scalar
#print axioms both_sp_comparisons
#print axioms supplement52_physical_original
#print axioms supplement52_physical_local_amplitude
end Flandrin.Graph
