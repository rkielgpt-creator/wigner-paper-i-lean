module
public import ExpVector
public import Condition
public import Ties
public import OMeas
public import Axis

@[expose] public section
namespace Flandrin
open Set Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
noncomputable section
def Zclock {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  ∫ x, orientation (List.ofFn x) ∂expVector a
theorem expVector_prob {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i) :
    IsProbabilityMeasure (expVector a) := by
  letI (i : Fin n) := isProbabilityMeasure_expMeasure (ha i)
  unfold expVector; infer_instance
theorem expVector_good {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i) :
    ∀ᵐ x ∂expVector a, Function.Injective x ∧ ∀ i, 0 ≤ x i := by
  letI (i : Fin n) := isProbabilityMeasure_expMeasure (ha i)
  letI (i : Fin n) := expMeasure_atomless (a i)
  refine (pi_ae_injective (fun i => expMeasure (a i))).and ?_
  apply ae_all_iff.mpr
  intro i
  exact (Measure.tendsto_eval_ae_ae (μ:=fun i => expMeasure (a i)) (i:=i)).eventually
    ((expMeasure_ae_pos _).mono fun _ h => h.le)
set_option maxHeartbeats 900000 in
theorem Zclock_condition {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i) (s : ℝ) (hs : 0<s) :
    Zclock (Fin.cons s a) =
      ∫ x, clockAvg s (fun t => ∏ j, orient t (x j)) * orientation (List.ofFn x) ∂expVector a := by
  letI (i : Fin n) := isProbabilityMeasure_expMeasure (ha i)
  letI := isProbabilityMeasure_expMeasure hs
  letI := expVector_prob a ha
  have Hcons : ∀ i : Fin (n+1), 0 < (Fin.cons s a : Fin (n+1) → ℝ) i := by
    intro i; induction i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hs
    | succ j => simpa only [Fin.cons_succ] using ha j
  letI (i : Fin (n+1)) := isProbabilityMeasure_expMeasure (Hcons i)
  let M := (expMeasure s).prod (expVector a)
  let G (p : ℝ × (Fin n → ℝ)) := (∏ j,orient p.1 (p.2 j)) * orientation (List.ofFn p.2)
  have hmeas : Measurable G := (Finset.measurable_prod Finset.univ (fun (j : Fin n) _ => measurable_orient measurable_fst ((measurable_pi_apply j).comp measurable_snd))).mul
    (measurable_olist (fun p : ℝ × (Fin n → ℝ) => p.2) (fun j => (measurable_pi_apply j).comp measurable_snd))
  have hi : Integrable G M := by
    apply (integrable_const (μ:=M) (1:ℝ)).mono' hmeas.aestronglyMeasurable
    apply Eventually.of_forall
    intro p
    simp only [G,Real.norm_eq_abs,abs_mul,Finset.abs_prod]
    exact mul_le_one₀ (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => abs_orient _ _))
      (abs_nonneg _) (abs_olist _)
  have hp : MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0)
      (expVector (Fin.cons s a)) M := by
    simpa only [expVector,M,Fin.cons_zero,Fin.zero_succAbove,Fin.cons_succ,Function.comp_apply] using
      measurePreserving_piFinSuccAbove (α:=fun _ : Fin (n+1) => ℝ) (fun i : Fin (n+1) => expMeasure ((Fin.cons s a : Fin (n+1) → ℝ) i)) (0 : Fin (n+1))
  have he : Zclock (Fin.cons s a) = ∫ p, G p ∂M := by
    rw [←hp.integral_comp' G]
    apply integral_congr_ae
    filter_upwards with x
    simp only [MeasurableEquiv.piFinSuccAbove_apply,G,List.ofFn_succ,orientation_cons,parity,List.map_ofFn,List.prod_ofFn,Fin.zero_succAbove,Function.comp_apply,Fin.removeNth_zero,Fin.tail,Fin.insertNthEquiv,Equiv.coe_fn_symm_mk]
    all_goals rfl
  rw [he, integral_prod_symm G hi]
  apply integral_congr_ae
  filter_upwards with x
  change (∫ t, (∏ j,orient t (x j))*orientation (List.ofFn x) ∂expMeasure s) = _
  rw [integral_mul_const,expLaw_avg s hs]
#print axioms Zclock_condition
end
end Flandrin
