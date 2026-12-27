module
public import SupplementGraphLineMeasurable

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV Set InverseCutoff
open scoped Topology Matrix.Norms.Operator ENNReal Real

variable {d : ℕ}

open WignerPaperISteinStreet
namespace MatrixStreet

open scoped Flandrin.Graph.MatrixStreet Matrix

def lineCost (R L : ℝ) :=
  coordinateCost L (volume (closedBall (0:ℝ) R)) (volume (closedBall (0:ℝ) (2*R)))

theorem line_modulate {g : ℝ → M} {K : ℝ → ℂ} {ρ R L : ℝ}
    (h : StreetEstimate Measure.addHaar volume (closedBall (1:M) ρ) (closedBall (1:M) ρ)
      (closedBall (0:ℝ) R) (closedBall 0 (2*R)) volume g id K L) (hR : 0 < R) (N : ℝ)
    (hs : ∀ t, K t * plusPhase t N ≠ 0 → |t| ≤ R) :
    LineScalar Measure.addHaar (closedBall (1:M) ρ) (closedBall (1:M) ρ)
      g (fun t => K t * plusPhase t N) (lineCost R L) := by
  have hm (x y : ℝ) : plusPhase (x+y) N = plusPhase x N * plusPhase y N := by
    simp only [plusPhase,←Complex.exp_add]
    congr 1
    push_cast
    ring
  apply h.character measurableSet_closedBall measurableSet_closedBall
    (measure_closedBall_pos volume _ hR).ne'
    (isCompact_closedBall _ _).measure_ne_top (isCompact_closedBall _ _).measure_ne_top
    (fun t => plusPhase t N) (by unfold plusPhase;fun_prop) hm (fun _ => plusPhase_norm _ _)
  intro x hx t ht
  have hp : plusPhase t N ≠ 0 := Complex.exp_ne_zero _
  have hz : |t| ≤ R := hs _ (mul_ne_zero ht hp)
  rw [mem_closedBall,dist_zero_right] at hx ⊢
  change ‖x+t‖ ≤ _
  rw [←Real.norm_eq_abs] at hz
  exact (norm_add_le _ _).trans (by linarith)

#print axioms line_modulate
end MatrixStreet
end Flandrin.Graph
