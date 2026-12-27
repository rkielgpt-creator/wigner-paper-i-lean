module
public import OpposingRowCellUpper
public import OpposingExteriorCells

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open Flandrin.OpposingTemporal.Stationary.Low Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingGlobal.Swap Flandrin.OpposingTemporal Flandrin.OpposingShell
open Wigner.PaperOneTrapasso
open scoped Real ContDiff SchwartzMap

/-- Uniform physical bound from a harmonic estimate for each middle-energy cell
and a pointwise estimate in the exterior. All summation is included. -/
theorem upper_from_two_estimates {ε : ℝ} (he : 0 < ε)
    (hMid : RowMiddleCells ε) (hExt : Exterior.Pointwise ε) :
    ∀ dim : ℕ, 1 ≤ dim → dim ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=dim) ε hR‖ ≤ C :=
  upper_from_retained_cells he hMid (Exterior.cells he hExt)

#print axioms upper_from_two_estimates
end Flandrin.InverseCutoff
