module
public import Axis
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Set MeasureTheory ENNReal Metric Filter
open scoped ENNReal
noncomputable section
/-- Pushforward of unweighted planar phase-space Lebesgue measure by squared
radius. Exact normalization (pi) is crucial when identifying the radial exponentials. -/
theorem complex_radius_axis :
    Measure.map (fun z : ℂ => ‖z‖^2) volume = (NNReal.pi : ℝ≥0∞) • posAxis := by
  let μ := Measure.map (fun z : ℂ => ‖z‖^2) volume
  let ν := (NNReal.pi : ℝ≥0∞) • posAxis
  have hu (r : ℝ) : μ (Iic r) = ENNReal.ofReal r * NNReal.pi := by
    unfold μ
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    by_cases hr : 0≤r
    · have he : (fun z : ℂ => ‖z‖^2) ⁻¹' Iic r = closedBall 0 (Real.sqrt r) := by
        ext z
        simp only [mem_preimage,mem_Iic,mem_closedBall,dist_zero_right]
        exact (Real.le_sqrt (norm_nonneg z) hr).symm
      rw [he,Complex.volume_closedBall,←ENNReal.ofReal_pow (Real.sqrt_nonneg r),Real.sq_sqrt hr]
    · have he : (fun z : ℂ => ‖z‖^2) ⁻¹' Iic r = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hr ((sq_nonneg ‖z‖).trans hz)
      simp [he,ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hr)]
  have hn (r : ℝ) : ν (Iic r) = ENNReal.ofReal r * NNReal.pi := by
    simp only [ν,posAxis,Measure.smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Iic]
    have he : Iic r ∩ Ioi (0:ℝ) = Ioc 0 r := by ext x; simp [and_comm]
    rw [he,Real.volume_Ioc]; simp [mul_comm]
  symm
  apply Measure.ext_of_Ioc' ν μ
  · intro a b _
    apply ne_of_lt (lt_of_le_of_lt (measure_mono (show Ioc a b ⊆ Iic b from fun _ h => h.2)) ?_)
    rw [hn]; finiteness
  intro a b hab
  rw [←Iic_sdiff_Iic]
  rw [measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic,measure_sdiff (Iic_subset_Iic.mpr hab.le) nullMeasurableSet_Iic]
  · rw [hn,hn,hu,hu]
  · rw [hu]; finiteness
  · rw [hn]; finiteness
#print axioms complex_radius_axis
end
end Flandrin
