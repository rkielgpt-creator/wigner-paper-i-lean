module
public import Ellipsoid

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology BigOperators
noncomputable section
theorem vacuumMass_prob {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    vacuumMass a R=(expVector a).real {x|sumLaw x<R} := by
  classical
  rw [vacuumMass,vacuum_cdf a ha R hR,delayed]
  let A := {x:Fin (d+1)→ℝ|sumLaw x<R}
  have hA : MeasurableSet A := measurableSet_lt sumLaw_meas measurable_const
  change (∫x,A.indicator (fun _=>(1:ℝ)) x ∂expVector a)=_
  rw [integral_indicator hA,setIntegral_const]; simp [A]
theorem vacuumMass_pos_lt_one {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    0<vacuumMass a R ∧ vacuumMass a R<1 := by
  letI (i:Fin (d+1)) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  letI : IsProbabilityMeasure (expVector a) := by unfold expVector; infer_instance
  let A := {x:Fin (d+1)→ℝ|sumLaw x<R}
  have hA : MeasurableSet A := measurableSet_lt sumLaw_meas measurable_const
  have hi : 0<(expVector a) A := (sum_open_slab_pos a ha 0 R le_rfl hR).trans_le (measure_mono (fun _ hx=>hx.2))
  have ho : 0<(expVector a) Aᶜ := (sum_open_slab_pos a ha R (R+1) hR.le (lt_add_one R)).trans_le (measure_mono (fun _ hx=>not_lt_of_gt hx.1))
  rw [vacuumMass_prob a ha R hR]
  change 0<(expVector a).real A ∧ (expVector a).real A<1
  exact ⟨ENNReal.toReal_pos hi.ne' (measure_ne_top _ _),by
    have hc := ENNReal.toReal_pos ho.ne' (measure_ne_top _ _)
    change 0<(expVector a).real Aᶜ at hc
    rw [measureReal_compl hA] at hc; simpa using hc⟩
theorem vacuumMass_tendsto_one {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) :
    Tendsto (vacuumMass a) atTop (𝓝 1) := by
  letI (i:Fin (d+1)) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  letI : IsProbabilityMeasure (expVector a) := by unfold expVector; infer_instance
  have he : delayed a (fun _=>1)=ᶠ[atTop]vacuumMass a := by
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht using (vacuum_cdf a ha t ht).symm
  apply Tendsto.congr' he
  change Tendsto (fun t=>∫x,(if sumLaw x<t then (1:ℝ) else 0) ∂expVector a) atTop _
  conv_rhs => rw [show (1:ℝ)=(∫_ : Fin (d+1)→ℝ,(1:ℝ) ∂expVector a) by simp]
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>(1:ℝ))
  · exact Eventually.of_forall (fun t=>(measurable_const.ite (measurableSet_lt sumLaw_meas measurable_const) measurable_const).aestronglyMeasurable)
  · exact Eventually.of_forall (fun t=>Eventually.of_forall (fun x=>by split_ifs <;> simp))
  · exact integrable_const 1
  · apply Eventually.of_forall; intro x
    apply Tendsto.congr' _ tendsto_const_nhds
    filter_upwards [eventually_gt_atTop (sumLaw x)] with t ht; simp [ht]
#print axioms vacuumMass_pos_lt_one
#print axioms vacuumMass_tendsto_one
end
end Flandrin
