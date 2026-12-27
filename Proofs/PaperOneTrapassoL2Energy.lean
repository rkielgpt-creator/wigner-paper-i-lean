module
public import PaperOneTrapassoSchurPair
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Topology.Sequences
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Exact relocated L² energy identity, used by both the
convolution extension and the independent finite rectangle operator
branch. The theorem and proof body are unchanged. -/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory Filter
open scoped SchwartzMap ComplexConjugate Topology

/-- Exact actual L² norm of a measurable representative. -/
theorem l2_energy_toLp_dot {u : ℝ→ℂ} (hu : MemLp u 2 volume) :
    Real.sqrt (∫ x,‖u x‖^2)=‖hu.toLp u‖ := by
  symm
  rw [Lp.norm_toLp,hu.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top,
    ENNReal.toReal_ofReal (by positivity)]
  norm_num [Real.sqrt_eq_rpow,Real.rpow_two,one_div]

#print axioms l2_energy_toLp_dot
end Wigner.PaperOneTrapasso
