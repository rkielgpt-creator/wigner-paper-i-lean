module
public import Dominance
public import ConvStrict

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology BigOperators
noncomputable section
theorem nil_cascade {n:ℕ} (hn:n=0) (a:Fin n→ℝ) : cascade n a=(fun _=>1) := by subst n; rfl
theorem nonempty_strict {n:ℕ} (hn:0<n) (a:Fin n→ℝ) (ha:∀i,0<a i) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), |cascade n a t|<1 := by
  cases n with
  | zero => omega
  | succ n => exact cascade_strict_near_origin a ha
theorem vacuum_cdf {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    modeCDF (fun _=>0) a R = delayed a (fun _=>1) R := by
  rw [actual_mode_representation _ _ ha R hR]
  rw [nil_cascade (n:=Fintype.card (poleSlots (fun _:Fin (d+1)=>0))) (by simp [poleSlots])]
theorem strict_excited_cdf {d:ℕ} (k:Fin (d+1)→ℕ) (hk:∃i,0<k i)
    (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    |modeCDF k a R| < modeCDF (fun _=>0) a R := by
  rw [actual_mode_representation k a ha R hR,vacuum_cdf a ha R hR]
  let n := Fintype.card (poleSlots k)
  let b := poleRate k a
  have hb (j:Fin n) : 0<b j := ha _
  exact delayed_strict a ha (cascade n b) ((cascade_continuous n).comp (continuous_const.prodMk continuous_id))
    (allpass_step_bound n b hb) (nonempty_strict (poleSlot_pos k hk) b hb) R hR
theorem mode_vacuum_dominates {d:ℕ} (k:Fin (d+1)→ℕ)
    (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    |modeCDF k a R| ≤ modeCDF (fun _=>0) a R := by
  rw [actual_mode_representation k a ha R hR,vacuum_cdf a ha R hR]
  exact delayed_abs_le a ha _ ((cascade_continuous _).comp (continuous_const.prodMk continuous_id))
    (allpass_step_bound _ _ (fun _=>ha _)) R
theorem mode_empty {d:ℕ} (k:Fin (d+1)→ℕ) (a:Fin (d+1)→ℝ) (R:ℝ) (hR:R≤0) :
    modeCDF k a R=0 := by
  letI : SigmaFinite posAxis := by unfold posAxis; infer_instance
  have hpos : ∀ᵐ x ∂radiiAxis (d+1), ∀ i,0<x i := ae_all_iff.mpr fun i =>
    (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin (d+1) => posAxis) (i:=i)).eventually (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  unfold modeCDF
  rw [←integral_indicator (measurableSet_le (Finset.measurable_sum _ (fun i _=>measurable_pi_apply i)) measurable_const)]
  apply integral_eq_zero_of_ae
  filter_upwards [hpos] with x hx
  have hsum : 0<∑ i,x i := Finset.sum_pos (fun i _=>hx i) Finset.univ_nonempty
  simp [Set.indicator, not_le_of_gt (lt_of_le_of_lt hR hsum)]
theorem all_mode_unit_bound {d:ℕ} (k:Fin (d+1)→ℕ) (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) :
    |modeCDF k a R|≤1 := by
  by_cases hR:0<R
  · apply (mode_vacuum_dominates k a ha R hR).trans
    rw [vacuum_cdf a ha R hR]
    exact delayed_one_le a ha R
  · simp [mode_empty k a R (le_of_not_gt hR)]
#print axioms strict_excited_cdf
#print axioms mode_vacuum_dominates
#print axioms all_mode_unit_bound
end
end Flandrin
