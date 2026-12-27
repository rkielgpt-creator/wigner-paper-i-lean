module
public import Allpass

@[expose] public section
namespace Flandrin
open Set Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology BigOperators
noncomputable section
theorem actual_clock_simple {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0<a i) (hd : Function.Injective a)
    (s : ℝ) (hs : 0<s) : (∫ t,cascade n a t ∂expMeasure s) = ∏ i,(a i-s)/(a i+s) := by
  cases n with
  | zero => letI := isProbabilityMeasure_expMeasure hs; simp [cascade]
  | succ n =>
    rw [cascade_distinct_eq a ha hd]
    have he : setWave (Finset.univ.image a) = simpleWave a := funext (setWave_simple a ha hd)
    rw [he,expLaw_avg _ hs]
    unfold clockAvg
    simpa only [mul_assoc,integral_const_mul] using simpleWave_laplace a ha hd s hs
/-- Every finite true causal all-pass step has the expected product as its
actual continuous-time Laplace integral, including arbitrary coalesced poles.
The limiting passage is valid under the positive exponential probability law. -/
theorem cascade_clock_transform {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i,0<a i) (s : ℝ) (hs : 0<s) :
    (∫ t,cascade n a t ∂expMeasure s) = ∏ i,(a i-s)/(a i+s) := by
  letI := isProbabilityMeasure_expMeasure hs
  let b (ε:ℝ) (i:Fin n) := a i + ε*(i.val:ℝ)
  have hb {ε:ℝ} (he : 0<ε) (i:Fin n) : 0<b ε i :=
    add_pos_of_pos_of_nonneg (ha i) (mul_nonneg he.le (by positivity))
  have hc (t:ℝ) : Tendsto (fun ε => cascade n (b ε) t) (𝓝[>]0) (𝓝 (cascade n a t)) := by
    have hc' : Continuous (fun ε : ℝ => cascade n (b ε) t) :=
      (cascade_continuous n).comp ((continuous_pi (fun i => by fun_prop)).prodMk continuous_const)
    simpa [b] using (hc'.continuousAt (x:=0)).continuousWithinAt (s:=Ioi 0) |>.tendsto
  have hI : Tendsto (fun ε => ∫ t,cascade n (b ε) t ∂expMeasure s) (𝓝[>]0)
      (𝓝 (∫ t,cascade n a t ∂expMeasure s)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall (fun ε => ((cascade_continuous n).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0<ε)
      filter_upwards [expMeasure_ae_pos s] with t ht
      simpa only [Real.norm_eq_abs] using allpass_step_bound n (b ε) (hb hε) t ht.le
    · exact integrable_const 1
    · exact Eventually.of_forall hc
  have hr : Tendsto (fun ε => ∏ i,(b ε i-s)/(b ε i+s)) (𝓝[>]0) (𝓝 (∏ i,(a i-s)/(a i+s))) := by
    have hc' : ContinuousAt (fun ε => ∏ i,(b ε i-s)/(b ε i+s)) 0 := by
      have hc_one (i : Fin n) : ContinuousAt (fun ε => (b ε i-s)/(b ε i+s)) 0 := by
        have hbcont : Continuous (fun ε:ℝ => b ε i) := continuous_const.add (continuous_id.mul continuous_const)
        exact (hbcont.continuousAt.sub continuousAt_const).div (hbcont.continuousAt.add continuousAt_const) (by simpa [b] using (add_pos (ha i) hs).ne')
      fun_prop
    simpa [b] using hc'.continuousWithinAt (s:=Ioi 0) |>.tendsto
  apply tendsto_nhds_unique hI (hr.congr' ?_)
  filter_upwards [eventually_distinct_perturb a,self_mem_nhdsWithin] with ε hd (hε:0<ε)
  exact (actual_clock_simple (b ε) (hb hε) hd s hs).symm
#print axioms cascade_clock_transform
end
end Flandrin
