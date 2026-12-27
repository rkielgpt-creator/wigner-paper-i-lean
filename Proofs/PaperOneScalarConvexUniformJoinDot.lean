module
public import PaperOneScalarCommonPlanarAdapterDot
public import PaperOneActualUniformConvexQuadraticBound

@[expose] public section

/-! Exact hypothesis-free *statement* linking the common pure-Mathlib
scalar interface to the actual Qutrit/Constant graph→convex proof
endpoint. The scalar adapter and the actual graph theorem
use the same hypothesis. No new analytic argument. -/
noncomputable section
namespace Wigner.PaperOneSpectral
open Wigner.PaperOneScalarCommon

theorem common_uniform_scalar_convex_bound_dot :
    UniformScalarConvexDiagonalBoundDot :=
  common_scalar_convex_bound_from_planar_dot physicalWigner_convex_diagonal_uniform_dot

#print axioms common_uniform_scalar_convex_bound_dot
end Wigner.PaperOneSpectral
