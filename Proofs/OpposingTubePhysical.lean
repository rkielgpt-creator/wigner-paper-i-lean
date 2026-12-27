module
public import OpposingTubeQuadrant
public import WignerSupplementSpecializedStreetOddSquareDot
public import SupplementGraphStripOdd

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory FixedCount OpposingGlobal Wigner.Opposing.Tube Set Flandrin.Graph
open scoped ContDiff

/-- The angular odd-square term follows from the single scalar mode.
The remaining tube input is restricted to normalized smooth cutoffs and
strictly positive frequencies. -/
theorem physical_from_mode_and_positive_quadrant
    {ε : ℝ} (hε : 0 < ε) (hOne : OneDimensionalOpposingUniform ε)
    (hAxis : ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ flip : Bool, ScalarOddLine d ε flip)
    (hMode : modeScalarInput ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  exact physical_small_dimensions_from_odd hε hOne
    (fun d h₂ h₄ => odd_bounds (by omega) (hAxis d h₂ h₄)
      (actualOddSquare_from_modeScalarInput_dot d (by omega) ε hMode))
    (tube_bound_of_positive_quadrant hε hTube)

#print axioms physical_from_mode_and_positive_quadrant
end Flandrin.InverseCutoff
