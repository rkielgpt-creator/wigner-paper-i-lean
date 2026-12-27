module
public import ShiftFrameCore
public import ShiftWindow
public import LocalBandPiece

@[expose] public section

/-! A local matrix curve suffices for the high-energy estimate.
No smooth dependence of the chosen diagonalizing frame is required. -/

noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Set
open scoped Matrix Matrix.Norms.Operator

variable {d : ℕ} {hd : 0 < d} {c C R M : ℝ} {A : OperatorMap d}

def ShiftMatrixCurve (hd : 0 < d) (A : OperatorMap d) (u : ℝ → PhysicalH d)
    (a c C M : ℝ) : Prop :=
  ∃ Q D : ℝ → ShiftMatrix d, ContinuousOn D (Icc (-5) 5) ∧
    (∀ t ∈ Icc (-5:ℝ) 5,
      (Q t).PosDef ∧ Sandwich (Q t) c C ∧ HasDerivAt Q (D t) t ∧ ‖D t‖ ≤ M) ∧
    (∀ t ∈ Icc (-4:ℝ) 4, ∃ x, embed hd x = u t ∧
      HasDerivAt u ((Complex.I*(a:ℂ)) • A (Q t) x) t)

theorem MatrixResolution.local_differential (hA : MatrixResolution hd A c C R)
    {u : ℝ → PhysicalH d} {a : ℝ} (h : ShiftMatrixCurve hd A u a c C M) :
    ShiftDifferential hd u a R (slopeCost A M) := by
  obtain ⟨Q,D,hD,hq,hu⟩ := h
  refine hA.differential (Q ∘ windowTime) (fun t => windowSlope t • D (windowTime t))
    (fun t => (hq _ (windowTime_mem t)).1) (fun t => (hq _ (windowTime_mem t)).2.1)
    ?_ ?_ ?_ ?_
  · exact fun t => (hq _ (windowTime_mem t)).2.2.1.scomp t (windowTime_deriv t)
  · exact windowSlope_cont.smul
      (hD.comp_continuous windowTime_cont windowTime_mem)
  · intro t
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (windowSlope_bound t)).trans
      (hq _ (windowTime_mem t)).2.2.2
  · intro t ht
    rw [Function.comp_apply,windowTime_eq ht]
    exact hu t ht

theorem MatrixResolution.axis (hA : MatrixResolution hd A c C R)
    {U : LocalFamily d} {v : PhysicalH d} {δ y N : ℝ}
    (h : ∀ r s : ℝ, r ∈ Icc (-4:ℝ) 4 → s ∈ Icc (-4:ℝ) 4 →
      1 < N*|δ^3*r*s| → ShiftMatrixCurve hd A
        (twiceShift (fun t => U (δ*t) y) r s v) (δ^3*r*s) c C M) :
    axisShift hd U v δ y N R (slopeCost A M) :=
  fun r s hr hs hn => hA.local_differential (h r s hr hs hn)

#print axioms MatrixResolution.local_differential
#print axioms MatrixResolution.axis
end Flandrin.Graph
