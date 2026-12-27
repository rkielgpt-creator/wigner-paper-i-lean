module
public import Bargmann
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions

@[expose] public section
namespace Flandrin
open Complex MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators
noncomputable section
/-- Strong L² continuity of the actual coherent packet, proved from its exact
Gram kernel; no norm-continuity of pointwise evaluation is assumed. -/
theorem packetLp_continuous (d:ℕ) : Continuous (@packetLp d) := by
  rw [continuous_iff_continuous_dist]
  have h (z w:Fin d→ℂ) : dist (packetLp z) (packetLp w) =
      Real.sqrt ((⟪packetLp z,packetLp z⟫-⟪packetLp z,packetLp w⟫-
      (⟪packetLp w,packetLp z⟫-⟪packetLp w,packetLp w⟫)).re) := by
    rw [dist_eq_norm,@norm_eq_sqrt_re_inner ℂ, inner_sub_left,inner_sub_right,inner_sub_right]
    rfl
  simp_rw [h,packetLp_gram]
  fun_prop
#print axioms packetLp_continuous
end
end Flandrin
