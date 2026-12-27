module
public import Expect

@[expose] public section
namespace Flandrin
open Set Finset MeasureTheory ProbabilityTheory Filter
open scoped BigOperators
noncomputable section
/-- Full deletion recurrence for the actual independent exponential-clock probability
integral. Rates need only be strictly positive; distinctness is not required. -/
theorem Zclock_rec {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i, 0<a i) (s : ℝ) (hs : 0<s) :
    Zclock (Fin.cons s a) = (-1:ℝ)^(n+1) * Zclock a +
    2*∑ i, (-1:ℝ)^i.val * ((a i)/(s+a i)) * Zclock (a ∘ i.succAbove) := by
  let μ := expVector a
  letI := expVector_prob a ha
  have hgood := expVector_good a ha
  let O (x : Fin (n+1) → ℝ) := orientation (List.ofFn x)
  let K (i : Fin (n+1)) (x : Fin (n+1) → ℝ) :=
    Real.exp (-(s*x i)) * orientation (List.ofFn (x ∘ i.succAbove))
  have hO : Integrable O μ := (integrable_const (μ:=μ) (1:ℝ)).mono'
    (measurable_olist id (fun j => measurable_pi_apply j)).aestronglyMeasurable
    (Eventually.of_forall (fun x => by simpa only [Real.norm_eq_abs] using abs_olist (List.ofFn x)))
  have hK (i : Fin (n+1)) : Integrable (K i) μ := by
    have hm : Measurable (K i) := (Real.measurable_exp.comp (measurable_const.mul (measurable_pi_apply i)).neg).mul
      (measurable_olist (fun x : Fin (n+1) → ℝ => x ∘ i.succAbove) (fun j => measurable_pi_apply _))
    apply (integrable_const (μ:=μ) (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [hgood] with x hx
    simp only [K,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_one₀ (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs.le (hx.2 i))))
      (abs_nonneg _) (abs_olist _)
  have hE (i : Fin (n+1)) : (∫ x, K i x ∂μ) = (a i)/(s+a i) * Zclock (a ∘ i.succAbove) := by
    have H := expVector_separate a ha i (fun t => Real.exp (-(s*t))) (fun y => orientation (List.ofFn y))
    rw [expLaw_decay _ _ (ha _) hs.le] at H
    exact H
  rw [Zclock_condition a ha s hs]
  change (∫ x, _ ∂μ) = _
  calc
    _ = ∫ x, (-1:ℝ)^(n+1)*O x + 2*∑ i, (-1:ℝ)^i.val * K i x ∂μ := by
      apply integral_congr_ae
      filter_upwards [hgood] with x hx
      simpa only [O,K,mul_assoc] using deletion_integrand x hx.1 hx.2 s hs
    _ = _ := by
      rw [integral_add (hO.const_mul _) ((integrable_finsetSum _ (fun i _ => (hK i).const_mul ((-1:ℝ)^i.val))).const_mul _)]
      rw [integral_const_mul, integral_const_mul 2, integral_finsetSum _ (fun i _ => (hK i).const_mul ((-1:ℝ)^i.val))]
      simp_rw [integral_const_mul,hE,mul_assoc]
      rfl
#print axioms Zclock_rec
end
end Flandrin
