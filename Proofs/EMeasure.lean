module
public import Axis
public import ExpVector
public import Density
public import Bound

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators
noncomputable section
theorem expVector_density {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i) :
    expVector a = (orthant n).withDensity (fun x => ENNReal.ofReal (∏ i, expWeight (a i) (x i))) := by
  letI : SigmaFinite posAxis := by unfold posAxis; infer_instance
  letI (i : Fin n) : IsProbabilityMeasure (posAxis.withDensity (fun t => ENNReal.ofReal (expWeight (a i) t))) := by
    rw [← expMeasure_axis]; exact isProbabilityMeasure_expMeasure (ha i)
  unfold expVector
  simp_rw [expMeasure_axis]
  apply pi_density
  · intro i
    apply Integrable.const_mul
    simpa only [posAxis,IntegrableOn,neg_mul] using integrableOn_exp_mul_Ioi (a := -(a i)) (neg_lt_zero.mpr (ha _)) 0
  · exact fun i t => mul_nonneg (ha i).le (Real.exp_pos _).le
/-- Exact expectation with respect to the usual product of exponential clock
probability measures and full Lebesgue-product determinant proof use the same law. -/
theorem expVector_eval {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i) (F : (Fin n → ℝ) → ℝ) :
    (∫ x, F x ∂expVector a) =
      (∏ i, a i) * ∫ x, F x * baseKernel a x ∂orthant n := by
  rw [expVector_density _ ha]
  have hm : Measurable (fun x : Fin n → ℝ => ENNReal.ofReal (∏ i,expWeight (a i) (x i))) := by
    unfold expWeight; fun_prop
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have ht : 0 ≤ ∏ i, expWeight (a i) (x i) := Finset.prod_nonneg fun i _ => mul_nonneg (ha i).le (Real.exp_pos _).le
  rw [ENNReal.toReal_ofReal ht]
  simp only [expWeight,Finset.prod_mul_distrib,smul_eq_mul,baseKernel]
  ring
#print axioms expVector_eval
end
end Flandrin
