module
public import WignerOpposingTubeRetainedMiddleActualDot
public import OpposingRowCellInput

@[expose] public section

namespace Wigner.Opposing.Tube

/-- Both retained positive-energy rows at fixed harmonic degree. -/
theorem row_middle_cells (e : ℝ) : RowMiddleCells e := by
  intro l E₀ E₁ C₁ C₀ ρ₀ ρ εE he hl hl' hE₀ hE hC hρ₀ hρ hρ' hεE hεbound n
  exact retained_middle_actual_high_intermediate_dot he hl hl' hE₀ hE hC hρ₀ hρ hρ'
    hεE hεbound n

#print axioms row_middle_cells

end Wigner.Opposing.Tube
