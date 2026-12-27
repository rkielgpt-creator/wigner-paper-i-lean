module
public import Mode
public import Fixed

@[expose] public section
namespace Flandrin
open Set MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators
noncomputable section
theorem exp_survival (s u : ℝ) (hs : 0<s) (hu : 0≤u) :
    (∫ t, (if u≤t then (1:ℝ) else 0) ∂expMeasure s) = Real.exp (-(s*u)) := by
  letI := isProbabilityMeasure_expMeasure hs
  have hi : Integrable (fun t => if t<u then (1:ℝ) else 0) (expMeasure s) :=
    (integrable_const 1).indicator measurableSet_Iio
  have h (t : ℝ) : (if u≤t then (1:ℝ) else 0)=1-(if t<u then (1:ℝ) else 0) := by
    by_cases h : u≤t <;> simp [h,not_lt.mpr,lt_of_not_ge]
  simp_rw [h]
  rw [integral_sub (integrable_const _) hi, integral_const, cdf_exp_lt _ _ hs hu]
  simp
/-- The literal Laplace transform of the entire thresholded signed radial volume
in all dimensions, including repeated frequencies and arbitrary Hermite degrees.
No denominator distinctness, partial fraction, or inversion assumption. -/
theorem modeCDF_transform {d : ℕ} (k : Fin d → ℕ) (a : Fin d → ℝ) (ha : ∀ i,0<a i)
    (s : ℝ) (hs : 0<s) :
    s*(∫ t in Ioi (0:ℝ), Real.exp (-(s*t))*modeCDF k a t) =
      ∏ i, ((a i)/(a i+s) * ((a i-s)/(a i+s))^(k i)) := by
  letI := isProbabilityMeasure_expMeasure hs
  letI : SigmaFinite posAxis := by unfold posAxis; infer_instance
  letI : SigmaFinite (radiiAxis d) := by unfold radiiAxis; infer_instance
  let W := modeWeight k a
  let S (x : Fin d → ℝ) := ∑ i, x i
  let U := {p : ℝ × (Fin d → ℝ) | S p.2 ≤ p.1}
  have hm : MeasurableSet U := measurableSet_le
    (Finset.measurable_sum _ (fun i _ => (measurable_pi_apply i).comp measurable_snd)) measurable_fst
  have hi : Integrable (Function.uncurry fun t x => if S x ≤ t then W x else 0)
      ((expMeasure s).prod (radiiAxis d)) :=
    ((mode_integrable k a ha).comp_snd (expMeasure s)).indicator hm
  have hpos : ∀ᵐ x ∂radiiAxis d, ∀ i,0<x i := by
    apply ae_all_iff.mpr
    intro i
    apply (Measure.tendsto_eval_ae_ae (μ:=fun _ : Fin d => posAxis) (i:=i)).eventually
    exact ae_restrict_mem measurableSet_Ioi
  have H (t : ℝ) : modeCDF k a t = ∫ x, (if S x ≤ t then W x else 0) ∂radiiAxis d := by
    unfold modeCDF
    exact (integral_indicator (measurableSet_le (Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)) measurable_const)).symm
  calc
    _ = ∫ t, modeCDF k a t ∂expMeasure s := by
      rw [expLaw_avg _ hs]
      unfold clockAvg
      rw [← integral_const_mul]
      apply integral_congr_ae; filter_upwards with t; ring
    _ = ∫ x, (∫ t, (if S x ≤ t then W x else 0) ∂expMeasure s) ∂radiiAxis d := by
      simp_rw [H]
      exact integral_integral_swap hi
    _ = ∫ x, Real.exp (-s* S x)*W x ∂radiiAxis d := by
      apply integral_congr_ae
      filter_upwards [hpos] with x hx
      simp_rw [show ∀ t:ℝ, (if S x ≤ t then W x else 0) = (if S x ≤ t then (1:ℝ) else 0)*W x by
        intro t; split <;> simp]
      rw [integral_mul_const, exp_survival _ _ hs (Finset.sum_nonneg fun i _ => (hx i).le),neg_mul]
    _ = _ := mode_tilt k a ha s hs.le
#print axioms modeCDF_transform
end
end Flandrin
