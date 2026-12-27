module
public import PaperOneRetainedRows
public import OpposingRowCellSelection

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open Flandrin.OpposingTemporal.Stationary.Low Flandrin.OpposingTemporal.Stationary.Local
open Flandrin.OpposingGlobal.Swap Flandrin.OpposingTemporal Flandrin.OpposingShell
open Wigner.PaperOneTrapasso
open scoped Real ContDiff SchwartzMap

/-- The remaining inputs are one middle estimate and one exterior estimate per cell. -/
theorem upper_from_retained_cells {ε : ℝ} (he : 0 < ε)
    (hMid : RowMiddleCells ε) (hExt : RowExteriorCells ε) :
    ∀ dim : ℕ, 1 ≤ dim → dim ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=dim) ε hR‖ ≤ C :=
  upper_from_retained_rows he (retained_rows_from_cells he hMid hExt)

#print axioms upper_from_retained_cells
end Flandrin.InverseCutoff
