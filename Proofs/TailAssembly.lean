module
public import RidgeAssembly
public import QuadratureTail

@[expose] public section

/-! Match the exterior operator on (-π,π) with the Hermite sum on a full turn. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped ComplexConjugate

variable {h : ℝ} (hh : 0 < h) (r : ℝ)

theorem tail_uniform (p : ℝ × ℝ) : ‖tailMask r p‖ ≤ 1 := by unfold tailMask; split <;> simp

def exteriorOp := averageOp (tail_measurable r) (tail_uniform r) hh

private theorem tail_inner (f : WaveSpace) (t : ℝ) :
    inner ℂ f (directionOp (tail_measurable r) (tail_uniform r) hh t f) =
      ↑(exteriorMass r (oscillatorRotation hh t f)) := by
  rw [directionOp, ridgeOperator_inner, exteriorMass, ← integral_complex_ofReal,
    ← integral_indicator (show MeasurableSet {x : ℝ | r < |x|} from
      measurableSet_lt measurable_const continuous_id.abs.measurable)]
  apply integral_congr_ae
  filter_upwards with x
  simp only [tailMask, Set.indicator, mem_ofPred_eq]
  split <;> simp [Complex.mul_conj']

theorem exteriorOp_diagonal (f : WaveSpace) :
    inner ℂ f (exteriorOp hh r f) = ↑(quadratureTail hh r f) := by
  have ht := quadrature_diagonal hh r (rotated hh (-π) f)
  simp only [rotated_inner, norm_mul, oscillatorPhase_unit, one_mul] at ht
  have he := (quadrature_diagonal hh r f).unique ht
  let G (t : ℝ) := exteriorMass r (oscillatorRotation hh t f)
  have hG (t : ℝ) :
      exteriorMass r (oscillatorRotation hh t (rotated hh (-π) f)) = G (t + -π) :=
    congrArg (exteriorMass r) (rotated_add hh t (-π) f).symm
  rw [he, quadratureTail]
  simp_rw [hG]
  rw [intervalIntegral.integral_comp_add_right G (-π), zero_add,
    show 2 * π + -π = π by ring, intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo, exteriorOp, averageOp_inner]
  simp_rw [tail_inner, integral_complex_ofReal]
  push_cast
  rfl

#print axioms exteriorOp_diagonal
end Wigner.Strip.Interior
