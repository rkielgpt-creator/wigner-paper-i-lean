module
public import Law
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Finset MeasureTheory Set
open scoped BigOperators
noncomputable section
def jumpAt (S : Finset ℝ) (x : ℝ) := ∏ u ∈ S.erase x, orient x u
theorem parity_jumps (S : Finset ℝ) (t : ℝ) (ht : t ∉ S) :
    (∏ u ∈ S, orient t u) = (-1:ℝ)^S.card + 2*∑ x ∈ S, (if x<t then jumpAt S x else 0) := by
  classical
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a S hmax ih =>
    have ha : a ∉ S := fun h => (lt_irrefl a) (hmax a h)
    have hta : t ≠ a := by intro e; exact ht (e ▸ Finset.mem_insert_self a S)
    have hts : t ∉ S := fun h => ht (Finset.mem_insert_of_mem h)
    have H := ih hts
    have hja : jumpAt (insert a S) a = 1 := by
      simp only [jumpAt,Finset.erase_insert ha]
      exact Finset.prod_eq_one fun y hy => by simp [orient,hmax _ hy]
    have hj (x : ℝ) (hx : x ∈ S) : jumpAt (insert a S) x = -jumpAt S x := by
      have hx' := hmax x hx
      have hn : a ∉ S.erase x := fun h => ha (Finset.mem_of_mem_erase h)
      simp only [jumpAt,Finset.erase_insert_of_ne hx'.ne']
      rw [Finset.prod_insert hn]
      simp [orient,hx',not_lt_of_gt hx']
    have hsum : (∑ x ∈ S, (if x<t then jumpAt (insert a S) x else 0)) =
        -(∑ x ∈ S, (if x<t then jumpAt S x else 0)) := by
      rw [←Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x hx => by rw [hj _ hx]; split_ifs <;> simp
    rw [Finset.prod_insert ha,Finset.card_insert_of_notMem ha,pow_succ,Finset.sum_insert ha,hsum,hja]
    rcases lt_or_gt_of_ne hta with h | h
    · rw [show orient t a = -1 by simp [orient,h,not_lt_of_gt h], if_neg (not_lt_of_gt h)]
      linarith
    · have he : (∏ u ∈ S, orient t u) = 1 := Finset.prod_eq_one fun y hy => by simp [orient,(hmax _ hy).trans h]
      rw [show orient t a = 1 by simp [orient,h], if_pos h]
      linarith
theorem clockAvg_tail (s c : ℝ) (hs : 0<s) (hc : 0≤c) :
    clockAvg s (fun t => if c<t then 1 else 0) = Real.exp (-(s*c)) := by
  have hind : (fun t : ℝ => s * Real.exp (-(s*t)) * (if c<t then (1:ℝ) else 0)) =
      (Ioi c).indicator (fun t => s * Real.exp (-(s*t))) := by
    funext t; by_cases h : c<t <;> simp [Set.indicator,h]
  unfold clockAvg
  rw [hind, integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi,max_eq_left hc,integral_const_mul]
  simp_rw [←neg_mul]
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
  field_simp
#print axioms parity_jumps
#print axioms clockAvg_tail
end
end Flandrin
