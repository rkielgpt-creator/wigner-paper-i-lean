module
public import Law
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal BigOperators
noncomputable section
/-- The literal scalar clock average with unrestricted test and positive rate
agrees with integration against mathlib's actual exponential probability measure. -/
theorem expLaw_avg (a : ℝ) (ha : 0<a) (F : ℝ → ℝ) :
    (∫ t, F t ∂expMeasure a) = clockAvg a F := by
  change (∫ t, F t ∂volume.withDensity (exponentialPDF a)) = _
  have hm : Measurable (exponentialPDF a) := (measurable_exponentialPDFReal _).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm (Eventually.of_forall fun t => ENNReal.ofReal_lt_top) F]
  unfold clockAvg
  rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : 0 ≤ t
  · simp [exponentialPDF_eq,ht,Set.indicator,ENNReal.toReal_ofReal (mul_nonneg ha.le (Real.exp_nonneg _))]
  · simp [exponentialPDF_eq,ht,Set.indicator]
theorem expLaw_decay (a s : ℝ) (ha : 0<a) (hs : 0≤s) :
    (∫ t, Real.exp (-(s*t)) ∂expMeasure a) = a/(s+a) := by
  rw [expLaw_avg _ ha]
  unfold clockAvg
  simp_rw [mul_assoc,←Real.exp_add,show ∀ t : ℝ, -(a*t)+ -(s*t) = (-(s+a))*t by intro t; ring]
  rw [integral_const_mul,integral_exp_mul_Ioi (by linarith : -(s+a)<0)]
  simp only [mul_zero,Real.exp_zero,neg_div_neg_eq]
  ring
def expVector {n : ℕ} (a : Fin n → ℝ) : Measure (Fin n → ℝ) := Measure.pi fun i => expMeasure (a i)
/-- Under arbitrary distinct or repeated positive rates, any single clock separates
from all the remaining labeled clocks; no order-statistic assumption is used. -/
theorem expVector_separate {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i, 0<a i)
    (i : Fin (n+1)) (F : ℝ → ℝ) (G : (Fin n → ℝ) → ℝ) :
    (∫ x, F (x i) * G (x ∘ i.succAbove) ∂expVector a) =
      (∫ t, F t ∂expMeasure (a i)) * ∫ y, G y ∂expVector (a ∘ i.succAbove) := by
  letI (i : Fin (n+1)) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  letI (j : Fin n) : IsProbabilityMeasure (expMeasure ((a ∘ i.succAbove) j)) := isProbabilityMeasure_expMeasure (ha _)
  have hp := measurePreserving_piFinSuccAbove (fun i => expMeasure (a i)) i
  unfold expVector
  rw [← integral_prod_mul]
  exact hp.integral_comp' (fun p => F p.1 * G p.2)
#print axioms expLaw_avg
#print axioms expLaw_decay
#print axioms expVector_separate
end
end Flandrin
