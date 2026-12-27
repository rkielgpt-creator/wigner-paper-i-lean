module
public import Fixed
public import Expect

@[expose] public section
namespace Flandrin
open Set MeasureTheory ProbabilityTheory Filter Finset
open scoped BigOperators
noncomputable section
def Zparity {n : ℕ} (a : Fin n → ℝ) (t : ℝ) : ℝ :=
  ∫ x, (∏ j, orient t (x j)) * orientation (List.ofFn x) ∂expVector a
/-- Pointwise deterministic analogue of the clock insertion formula; explicitly
identifies the parity function itself rather than a formal Laplace multiplier. -/
theorem Zparity_formula {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i,0<a i) (t : ℝ) (ht : 0≤t) :
    Zparity a t = (-1:ℝ)^(n+1)*Zclock a +
    2*∑ i, (-1:ℝ)^i.val*(1-Real.exp (-(a i*t))) * Zclock (a ∘ i.succAbove) := by
  let μ := expVector a
  letI := expVector_prob a ha
  letI (i : Fin (n+1)) := isProbabilityMeasure_expMeasure (ha i)
  letI (i : Fin (n+1)) := expMeasure_atomless (a i)
  have hd := expVector_good a ha
  have ht' : ∀ᵐ x ∂μ, ∀ i,t ≠ x i := ae_all_iff.mpr (fun i =>
    (Measure.ae_eval_ne (fun j => expMeasure (a j)) i t).mono fun x h => Ne.symm h)
  let O (x : Fin (n+1) → ℝ) := orientation (List.ofFn x)
  let K (i : Fin (n+1)) (x : Fin (n+1) → ℝ) := (if x i<t then (1:ℝ) else 0) * orientation (List.ofFn (x ∘ i.succAbove))
  have hO : Integrable O μ := (integrable_const (μ:=μ) (1:ℝ)).mono'
    (measurable_olist id (fun j => measurable_pi_apply j)).aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using abs_olist (List.ofFn x)))
  have hK (i : Fin (n+1)) : Integrable (K i) μ := by
    have hm : Measurable (K i) := (Measurable.ite (measurableSet_lt (measurable_pi_apply i) measurable_const) measurable_const measurable_const).mul
      (measurable_olist (fun x : Fin (n+1) → ℝ => x ∘ i.succAbove) (fun j => measurable_pi_apply _))
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hm.aestronglyMeasurable
    apply Eventually.of_forall
    intro x; by_cases h : x i < t <;> simp [K,h,Real.norm_eq_abs,abs_olist]
  have hE (i : Fin (n+1)) : (∫ x, K i x ∂μ) = (1-Real.exp (-(a i*t)))*Zclock (a ∘ i.succAbove) := by
    have H := expVector_separate a ha i (fun u => if u<t then (1:ℝ) else 0) (fun y => orientation (List.ofFn y))
    rw [cdf_exp_lt _ _ (ha i) ht] at H
    exact H
  unfold Zparity
  calc
    _ = ∫ x, (-1:ℝ)^(n+1)*O x + 2*∑ i, (-1:ℝ)^i.val * K i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hd,ht'] with x hx ht'
      simpa only [O,K,mul_assoc] using fixed_deletion x hx.1 t ht'
    _ = _ := by
      rw [integral_add (hO.const_mul _) ((integrable_finsetSum _ (fun i _ => (hK i).const_mul ((-1:ℝ)^i.val))).const_mul _)]
      rw [integral_const_mul, integral_const_mul 2, integral_finsetSum _ (fun i _ => (hK i).const_mul ((-1:ℝ)^i.val))]
      simp_rw [integral_const_mul,hE,mul_assoc]
      rfl
#print axioms Zparity_formula
end
end Flandrin
