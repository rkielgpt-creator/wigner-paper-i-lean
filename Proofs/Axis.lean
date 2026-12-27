module
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
def posAxis : Measure ℝ := volume.restrict (Ioi 0)
def expWeight (a t : ℝ) := a*Real.exp (-(a*t))
theorem expMeasure_axis (a : ℝ) :
    expMeasure a = posAxis.withDensity (fun t => ENNReal.ofReal (expWeight a t)) := by
  unfold posAxis
  rw [←withDensity_indicator measurableSet_Ioi]
  apply withDensity_congr_ae
  filter_upwards [(volume : Measure ℝ).ae_ne 0] with t ht
  change exponentialPDF a t = _
  rcases lt_or_gt_of_ne ht with h|h
  · simp [exponentialPDF_eq, expWeight, Set.indicator,h,not_le_of_gt h,not_lt_of_gt h]
  · simp [exponentialPDF_eq, expWeight, Set.indicator,h,h.le]
theorem expMeasure_ae_pos (a : ℝ) : ∀ᵐ t ∂expMeasure a, 0<t := by
  rw [expMeasure_axis]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
theorem expMeasure_atomless (a : ℝ) : NullSingletonClass (expMeasure a) := by
  rw [expMeasure_axis]
  unfold posAxis
  infer_instance
#print axioms expMeasure_axis
end
end Flandrin
