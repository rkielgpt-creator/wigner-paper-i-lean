module
public import Orientation
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open MeasureTheory
open scoped BigOperators
noncomputable section
theorem measurable_orient {α : Type*} [MeasurableSpace α] {f g : α → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable (fun x => orient (f x) (g x)) := by
  apply Measurable.ite (measurableSet_lt hg hf) measurable_const
  exact Measurable.ite (measurableSet_lt hf hg) measurable_const measurable_const
theorem abs_orient (t x : ℝ) : |orient t x| ≤ 1 := by unfold orient; split_ifs <;> norm_num
theorem measurable_olist {α : Type*} [MeasurableSpace α] {n : ℕ} (f : α → Fin n → ℝ)
    (hf : ∀ j, Measurable (fun x => f x j)) :
    Measurable (fun x => orientation (List.ofFn (f x))) := by
  induction n with
  | zero => simp [orientation_nil]
  | succ n ih =>
    simp only [List.ofFn_succ,orientation_cons,parity,List.map_ofFn,List.prod_ofFn,Function.comp_apply]
    apply Measurable.mul
    · change Measurable (fun x => ∏ j : Fin n, orient (f x 0) (f x j.succ))
      exact Finset.measurable_prod Finset.univ (fun (j : Fin n) _ => measurable_orient (hf 0) (hf j.succ))
    · exact ih (fun x j => f x j.succ) (fun j => hf j.succ)
theorem abs_parity (t : ℝ) (L : List ℝ) : |parity t L| ≤ 1 := by
  induction L with
  | nil => simp [parity]
  | cons v vs hv =>
    change |orient t v * parity t vs| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (abs_orient _ _) (abs_nonneg _) hv
theorem abs_olist (L : List ℝ) : |orientation L| ≤ 1 := by
  induction L with
  | nil => simp [orientation_nil]
  | cons t L ih =>
    rw [orientation_cons,abs_mul]
    exact mul_le_one₀ (abs_parity t L) (abs_nonneg _) ih
#print axioms measurable_olist
end
end Flandrin
