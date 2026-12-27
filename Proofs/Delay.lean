module
public import ExpVector
public import Axis
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section
namespace Flandrin
open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
/-- Memorylessness used as an exact integral identity for an arbitrary real
test (not merely an exponential marker). Uses translation invariance of real
Lebesgue measure after the positive-density change of measure. -/
theorem exp_delay (s v : ℝ) (hs : 0<s) (hv : 0≤v) (f : ℝ → ℝ) :
    (∫ t,(if v<t then f (t-v) else 0) ∂expMeasure s) =
      Real.exp (-(s*v))*(∫ t,f t ∂expMeasure s) := by
  rw [expLaw_avg _ hs, expLaw_avg _ hs]
  unfold clockAvg
  let F (t : ℝ) := s*Real.exp (-(s*t))*f (t-v)
  have he (t:ℝ) : s*Real.exp (-(s*t))*(if v<t then f (t-v) else 0) =
      (Ioi v).indicator F t := by by_cases h:v<t <;> simp [Set.indicator,F,h]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (show Ioi v ⊆ Ioi 0 from fun _ hx => lt_of_le_of_lt hv hx)]
  have hm := (measurePreserving_add_right (volume:Measure ℝ) v).setIntegral_preimage_emb
    ((Homeomorph.addRight v).isClosedEmbedding.measurableEmbedding) F (Ioi v)
  have hd : (fun x:ℝ => x+v) ⁻¹' Ioi v = Ioi 0 := by ext x; simp
  rw [hd] at hm
  rw [←hm,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  dsimp [F]
  rw [add_sub_cancel_right,show -(s*(x+v))=(-(s*v))+(-(s*x)) by ring,Real.exp_add]
  ring
#print axioms exp_delay
end
end Flandrin
