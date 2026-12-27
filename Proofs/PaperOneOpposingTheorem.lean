module
public import PaperOneQuadraticSets
public import OpposingRowMiddle
public import OpposingExteriorDot

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open scoped Real ContDiff ComplexInnerProductSpace

/-- Supplement Proposition 6.1 over the full frequency plane, with complex cutoff. -/
theorem uniform_caustic_integral {ε : ℝ} (he : 0 < ε) :
    ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℂ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, χ (tubeCoordinate ε p) •
          (tubeWeight ε R⁻¹ p.1 p.2 R j •
           globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)) p)‖ ≤ C :=
  tube_complex_from_two_estimates he (row_middle_cells ε) (Exterior.literal ε)

/-- Supplement Theorem 4.1, with no frequency or scalar hypotheses. -/
theorem uniform_opposing_upper {ε : ℝ} (he : 0 < ε) :
    ∀ dim : ℕ, 1 ≤ dim → dim ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=dim) ε hR‖ ≤ C :=
  upper_from_two_estimates he (row_middle_cells ε) (Exterior.literal ε)

/-- Article Theorem 2.11, upper branch, on the stated quadratic intersection. -/
theorem uniform_opposing_intersection {ε : ℝ} (he : 0 < ε) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R →
      ∃ A : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint A ∧ ‖A‖ ≤ C ∧
        ∀ F G : PhysicalH d,
          (∫ x in opposingIntersection d ε R, wignerPhase F G x ∂phaseVolume d) =
            ⟪G, A F⟫ :=
  intersection_from_two_estimates he (row_middle_cells ε) (Exterior.literal ε)

#print axioms uniform_caustic_integral
#print axioms uniform_opposing_upper
#print axioms uniform_opposing_intersection
end Flandrin.InverseCutoff
