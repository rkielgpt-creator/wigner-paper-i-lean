module
public import EMeasure
public import VList

@[expose] public section
namespace Flandrin
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
theorem olist_sign {n : ℕ} (x : Fin n → ℝ) :
    orientation (List.ofFn x) = dimSign n * vSign x := by
  rw [vandermonde_orientation, ←mul_assoc,dimSign_sq,one_mul]
/-- The actual expectation ratio of the labeled clocks in the standard
exponential probability law is bounded. No determinant or positive density is
assumed in the statement. Vanishing denominators require separate treatment. -/
theorem expVector_parity_bound {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0<a i)
    (t : ℝ) :
    |(∫ x, (∏ j, orient t (x j)) * orientation (List.ofFn x) ∂expVector a) /
      (∫ x, orientation (List.ofFn x) ∂expVector a)| ≤ 1 := by
  let f (x : Fin n → ℝ) := ∏ j, orient t (x j)
  have hm : Measurable f := by
    apply Finset.measurable_prod
    intro j _
    apply Measurable.ite (measurableSet_lt (measurable_pi_apply j) measurable_const) measurable_const
    exact Measurable.ite (measurableSet_lt measurable_const (measurable_pi_apply j)) measurable_const measurable_const
  have hb (x : Fin n → ℝ) : |f x| ≤ 1 := by
    unfold f
    rw [Finset.abs_prod]
    apply Finset.prod_le_one₀ (fun _ _ => abs_nonneg _)
    intro i _
    unfold orient
    split_ifs <;> norm_num
  have hperm (σ : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : f (x ∘ σ)=f x :=
    Equiv.prod_comp σ (fun i => orient t (x i))
  have H := independent_signed_observable a ha f hm hb hperm
  have hD : dimSign n ≠ 0 := by intro h; simpa [h] using dimSign_sq n
  have hA : (∏ i, a i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (ha i).ne')
  change |(∫ x, f x * orientation (List.ofFn x) ∂expVector a) /
       (∫ x, orientation (List.ofFn x) ∂expVector a)| ≤ 1
  rw [expVector_eval _ ha,expVector_eval _ ha]
  simp_rw [olist_sign,show ∀ (x : Fin n → ℝ), (f x*(dimSign n*vSign x))*baseKernel a x =
    dimSign n* ((f x*vSign x)*baseKernel a x) by intro x; ring]
  simp_rw [mul_assoc (dimSign n),integral_const_mul (dimSign n)]
  rw [mul_div_mul_left _ _ hA, mul_div_mul_left _ _ hD]
  exact H
#print axioms expVector_parity_bound
end
end Flandrin
