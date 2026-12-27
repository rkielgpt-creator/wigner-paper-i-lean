module
public import AllClock
public import Delay

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped Topology BigOperators
noncomputable section
def sumLaw {d:ℕ} (x:Fin d→ℝ) := ∑ i,x i
def delayed {d:ℕ} (a:Fin d→ℝ) (f:ℝ→ℝ) (t:ℝ) :=
  ∫ x, (if sumLaw x<t then f (t-sumLaw x) else 0) ∂expVector a
theorem sumLaw_pos {d:ℕ} (a:Fin d→ℝ) (ha:∀i,0<a i) :
    ∀ᵐ x ∂expVector a, 0≤sumLaw x := by
  letI (i:Fin d) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  have h : ∀ᵐ x ∂expVector a, ∀ i,0<x i := ae_all_iff.mpr (fun i =>
    (Measure.tendsto_eval_ae_ae (μ:=fun i=>expMeasure (a i)) (i:=i)).eventually (expMeasure_ae_pos (a i)))
  filter_upwards [h] with x hx
  exact Finset.sum_nonneg fun i _ => (hx i).le
theorem sumLaw_meas {d:ℕ} : Measurable (@sumLaw d) := Finset.measurable_sum _ (fun i _ => measurable_pi_apply i)
theorem sumLaw_clock {d:ℕ} (a:Fin d→ℝ) (ha:∀i,0<a i) (s:ℝ) (hs:0≤s) :
    (∫ x,Real.exp (-(s*sumLaw x)) ∂expVector a)=∏ i,a i/(a i+s) := by
  letI (i:Fin d) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  have h (x:Fin d→ℝ) : Real.exp (-(s*sumLaw x)) = ∏ i,Real.exp (-(s*x i)) := by
    rw [←Real.exp_sum]; congr 1; simp [sumLaw,Finset.mul_sum]
  simp_rw [h]; unfold expVector
  rw [integral_fintype_prod_eq_prod (μ:=fun i=>expMeasure (a i)) (fun _ u =>Real.exp (-(s*u)))]
  exact Finset.prod_congr rfl fun i _ => (expLaw_decay _ _ (ha i) hs).trans (by rw [add_comm])
theorem delayed_transform {d:ℕ} (a:Fin d→ℝ) (ha:∀i,0<a i) (f:ℝ→ℝ) (hf:Continuous f)
    (hb:∀t,0≤t → |f t|≤1) (s:ℝ) (hs:0<s) :
    (∫ t,delayed a f t ∂expMeasure s) = (∏ i,a i/(a i+s))*(∫ t,f t ∂expMeasure s) := by
  letI (i:Fin d) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  letI : IsProbabilityMeasure (expVector a) := by unfold expVector; infer_instance
  letI := isProbabilityMeasure_expMeasure hs
  let S := @sumLaw d
  let K (p:ℝ×(Fin d→ℝ)) := if S p.2<p.1 then f (p.1-S p.2) else 0
  have hM : Measurable K := (hf.measurable.comp (measurable_fst.sub (sumLaw_meas.comp measurable_snd))).ite
    (measurableSet_lt (sumLaw_meas.comp measurable_snd) measurable_fst) measurable_const
  have hi : Integrable K ((expMeasure s).prod (expVector a)) := by
    apply (integrable_const (1:ℝ)).mono' hM.aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    dsimp [K]; split_ifs with hp
    · exact hb _ (sub_nonneg.mpr hp.le)
    · simp
  unfold delayed
  rw [integral_integral_swap hi]
  calc
    _ = ∫ x, Real.exp (-(s*sumLaw x))*(∫ t,f t ∂expMeasure s) ∂expVector a := by
      apply integral_congr_ae
      filter_upwards [sumLaw_pos a ha] with x hx
      exact exp_delay s _ hs hx f
    _ = _ := by rw [integral_mul_const,sumLaw_clock a ha s hs.le]
theorem delayed_abs_le {d:ℕ} (a:Fin d→ℝ) (ha:∀i,0<a i) (f:ℝ→ℝ) (hf:Continuous f)
    (hb:∀t,0≤t → |f t|≤1) (t:ℝ) :
    |delayed a f t|≤delayed a (fun _=>1) t := by
  letI (i:Fin d) : IsProbabilityMeasure (expMeasure (a i)) := isProbabilityMeasure_expMeasure (ha i)
  letI : IsProbabilityMeasure (expVector a) := by unfold expVector; infer_instance
  unfold delayed
  rw [←Real.norm_eq_abs]
  have hi : Integrable (fun x:Fin d→ℝ=>if sumLaw x<t then (1:ℝ) else 0) (expVector a) :=
    (integrable_const (1:ℝ)).indicator (measurableSet_lt sumLaw_meas measurable_const)
  apply norm_integral_le_of_norm_le hi
  apply Eventually.of_forall
  intro x
  split_ifs with hx
  · exact hb _ (sub_nonneg.mpr hx.le)
  · simp
#print axioms delayed_transform
#print axioms delayed_abs_le
end
end Flandrin
