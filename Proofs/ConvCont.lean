module
public import Conv
public import AtomCut

@[expose] public section
namespace Flandrin
open Set MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology BigOperators
noncomputable section
theorem delayed_cont {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (f:ℝ→ℝ) (hf:Continuous f)
    (hb:∀t,0≤t → |f t|≤1) : Continuous (delayed a f) := by
  letI (i:Fin (d+1)) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  letI (i:Fin (d+1)) : NullSingletonClass (expMeasure (a i)) := expMeasure_atomless _
  letI : IsProbabilityMeasure (expVector a) := by unfold expVector; infer_instance
  unfold delayed
  apply continuous_iff_continuousAt.mpr
  intro R
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall (fun t => ((hf.measurable.comp (measurable_const.sub sumLaw_meas)).ite
      (measurableSet_lt sumLaw_meas measurable_const) measurable_const).aestronglyMeasurable)
  · apply Eventually.of_forall; intro t
    apply Eventually.of_forall
    intro x
    split_ifs with h
    · exact hb _ (sub_nonneg.mpr h.le)
    · simp
  · exact integrable_const 1
  · filter_upwards [sum_ae_ne (fun i=>expMeasure (a i)) R] with x hx
    change sumLaw x≠R at hx
    rcases lt_or_gt_of_ne hx with h | h
    · rw [if_pos h]
      apply Tendsto.congr' _ ((hf.comp (continuous_id.sub continuous_const)).continuousAt.tendsto)
      filter_upwards [eventually_gt_nhds h] with t ht
      simp [ht]
    · rw [if_neg (not_lt_of_gt h)]
      apply Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [eventually_lt_nhds h] with t ht
      simp [not_lt_of_gt ht]
#print axioms delayed_cont
end
end Flandrin
