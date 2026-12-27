module
public import ConvCont
public import MultiRate
public import ClockUnique

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology BigOperators
noncomputable section
theorem uniform_mode {d:ℕ} (k:Fin d→ℕ) (a:Fin d→ℝ) (ha:∀i,0<a i) (R:ℝ) :
    |modeCDF k a R| ≤ ∫ x, ‖modeWeight k a x‖ ∂radiiAxis d := by
  unfold modeCDF
  exact (norm_integral_le_integral_norm _).trans (setIntegral_le_integral (mode_integrable k a ha).norm (Eventually.of_forall (fun x=>norm_nonneg _)))
theorem delayed_one_le {d:ℕ} (a:Fin d→ℝ) (ha:∀i,0<a i) (R:ℝ) : delayed a (fun _=>1) R≤1 := by
  letI (i:Fin d):IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  letI : IsProbabilityMeasure (expVector a) := by unfold expVector; infer_instance
  unfold delayed
  calc
    _ ≤ ∫ _ : Fin d→ℝ,(1:ℝ) ∂expVector a := integral_mono_of_nonneg (Eventually.of_forall (fun x=>by split_ifs <;> simp)) (integrable_const _) (Eventually.of_forall (fun x=>by split_ifs <;> simp))
    _ = _ := by simp
/-- The exact signed anisotropic Hermite radial CDF is the positive waiting-time
average of a genuine all-pass cascade for any multiindex, including coalescing
frequencies. This is a statement at every positive threshold, not just a
Laplace identity or a statement off a null set. -/
theorem actual_mode_representation {d:ℕ} (k:Fin (d+1)→ℕ) (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    modeCDF k a R = delayed a (cascade _ (poleRate k a)) R := by
  let n := Fintype.card (poleSlots k)
  let b := poleRate k a
  let f := cascade n b
  have hb (j:Fin n) : 0<b j := ha _
  have hF : Continuous f := (cascade_continuous n).comp (continuous_const.prodMk continuous_id)
  have hFB (t:ℝ) (ht:0≤t) : |f t|≤1 := allpass_step_bound n b hb t ht
  have hD := delayed_cont a ha f hF hFB
  have hC := modeCDF_cont k a ha
  let M := ∫ x, ‖modeWeight k a x‖ ∂radiiAxis (d+1)
  have h1 (t:ℝ) : |modeCDF k a t| ≤ M := uniform_mode k a ha t
  have h2 (t:ℝ) : |delayed a f t|≤1 := (delayed_abs_le a ha f hF hFB t).trans (delayed_one_le a ha t)
  apply clock_injective _ _ hC hD (M+1) (fun t _=> (show |modeCDF k a t-delayed a f t|≤|modeCDF k a t|+|delayed a f t| by simpa only [Real.norm_eq_abs] using norm_sub_le (modeCDF k a t) (delayed a f t)).trans (add_le_add (h1 t) (h2 t))) _ _ _ R hR
  · intro s hs
    have hprod : (∏ j,(b j-s)/(b j+s)) = ∏ i,((a i-s)/(a i+s))^(k i) := poleRate_prod k a (fun t=>(t-s)/(t+s))
    rw [delayed_transform a ha f hF hFB s hs,cascade_clock_transform b hb s hs,hprod]
    rw [expLaw_avg _ hs]
    unfold clockAvg
    simp_rw [mul_assoc,integral_const_mul]
    rw [modeCDF_transform k a ha s hs,Finset.prod_mul_distrib]
  · intro s hs
    letI := isProbabilityMeasure_expMeasure hs
    exact (integrable_const M).mono' hC.aestronglyMeasurable (Eventually.of_forall h1)
  · intro s hs
    letI := isProbabilityMeasure_expMeasure hs
    exact (integrable_const (1:ℝ)).mono' hD.aestronglyMeasurable (Eventually.of_forall h2)
#print axioms actual_mode_representation
end
end Flandrin
