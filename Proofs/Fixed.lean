module
public import Condition
public import Axis
public import ExpVector

@[expose] public section
namespace Flandrin
open Finset Set MeasureTheory ProbabilityTheory
open scoped BigOperators
noncomputable section
theorem cdf_exp_lt (a t : ℝ) (ha : 0<a) (ht : 0≤t) :
    (∫ x, (if x<t then (1:ℝ) else 0) ∂expMeasure a) = 1-Real.exp (-(a*t)) := by
  letI := isProbabilityMeasure_expMeasure ha
  letI := expMeasure_atomless a
  have H := cdf_expMeasure_eq ha t
  rw [cdf_eq_real,if_pos ht] at H
  rw [←H,←integral_indicator_one measurableSet_Iic]
  apply integral_congr_ae
  filter_upwards [(expMeasure a).ae_ne t] with x hx
  rcases lt_or_gt_of_ne hx with h | h <;> simp [Set.indicator,h,h.le,not_le_of_gt h,not_lt_of_gt h]
theorem fixed_deletion {n : ℕ} (x : Fin (n+1) → ℝ) (hx : Function.Injective x)
    (t : ℝ) (ht : ∀ i, t ≠ x i) :
    (∏ j, orient t (x j)) * orientation (List.ofFn x) =
      (-1:ℝ)^(n+1) * orientation (List.ofFn x) +
      2*∑ i, (-1:ℝ)^i.val * (if x i<t then 1 else 0) * orientation (List.ofFn (x ∘ i.succAbove)) := by
  classical
  let S := Finset.univ.image x
  have htS : t ∉ S := by
    intro h; obtain ⟨i,_,hi⟩ := Finset.mem_image.mp h; exact ht i hi.symm
  have H := parity_jumps S t htS
  simp only [S,Finset.prod_image hx.injOn,Finset.sum_image hx.injOn,Finset.card_image_of_injective _ hx,Finset.card_fin] at H
  rw [H,add_mul,mul_assoc,Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  split_ifs with h
  · simpa using tuple_jump_delete x hx i
  · simp
#print axioms fixed_deletion
#print axioms cdf_exp_lt
end
end Flandrin
