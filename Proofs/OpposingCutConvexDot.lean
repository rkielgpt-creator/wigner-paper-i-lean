module
public import InverseShearGeometryDot
public import InverseTwoStepCutDot
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Tactic

@[expose] public section

/-! The actual two opposing quadratic sublevels form a closed convex
body in the existing physical phase-space coordinates. This is the
geometric interface needed for the separately proved planar Trapasso
bound in dimension one. No assertion about the finite-index graph
analytic estimate or its Fin-1 Wigner/measure transport is made. -/
noncomputable section
namespace Flandrin.OpposingGlobal
open Set MeasureTheory
open Flandrin.InverseCutoff
open scoped BigOperators

theorem roundPhaseCut_ball {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    phaseCut (d:=d) (fun _=>1) R =
      (roundCoordinates d).toLinearMap ⁻¹'
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) (Real.sqrt R) := by
  ext z
  rw [mem_preimage,EuclideanSpace.closedBall_zero_eq _ (Real.sqrt_nonneg R)]
  change quadraticWindow (fun _=>1) z ≤ R ↔
    (∑ i, (roundCoordinates d z i)^2) ≤ (Real.sqrt R)^2
  rw [Fintype.sum_sum_type,Real.sq_sqrt hR]
  simp only [roundCoordinates_inl,roundCoordinates_inr,quadraticWindow,one_mul,Finset.sum_add_distrib]

theorem roundPhaseCut_convex {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    Convex ℝ (phaseCut (d:=d) (fun _=>1) R) := by
  rw [roundPhaseCut_ball hR]
  exact (convex_closedBall _ _).linear_preimage (roundCoordinates d).toLinearMap

theorem paperCut_convex {d : ℕ} (ε : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Convex ℝ (paperCut (d:=d) ε R) := by
  unfold paperCut paperB
  rw [common_shear_balls]
  have hcv := roundPhaseCut_convex (d:=d) hR
  have hp (h : ℝ) : tiltPhase (d:=d) h =
      ((sympP (tiltMatrix d h) (tilt_symplectic d h)).toLinearMap : PhaseX d → PhaseX d) := by
    funext z
    exact (tilt_phase_eq h z).symm
  rw [hp (ε/2),hp (-(ε/2))]
  exact (hcv.linear_preimage _).inter (hcv.linear_preimage _)

theorem paperCut_closed {d : ℕ} (ε R : ℝ) :
    IsClosed (paperCut (d:=d) ε R) := by
  change IsClosed ({z : PhaseX d | paperQPlus ε z≤R} ∩ {z | paperQMinus ε z≤R})
  exact (isClosed_le (paperQPlus_continuous ε) continuous_const).inter
    (isClosed_le (paperQMinus_continuous ε) continuous_const)

theorem paperCut_one_dimensional_convex_closed (ε : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    Convex ℝ (paperCut (d:=1) ε R) ∧ IsClosed (paperCut (d:=1) ε R) :=
  ⟨paperCut_convex ε hR,paperCut_closed ε R⟩

#print axioms roundPhaseCut_convex
#print axioms paperCut_convex
#print axioms paperCut_closed
#print axioms paperCut_one_dimensional_convex_closed
end Flandrin.OpposingGlobal
