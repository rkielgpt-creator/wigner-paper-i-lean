module
public import Moment
public import Orientation
public import Mathlib.Data.List.FinRange
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
namespace Flandrin
open Finset MeasureTheory
open scoped BigOperators
noncomputable section
theorem ofFn_skip {n : ℕ} (x : Fin (n+1) → ℝ) (i : Fin (n+1)) :
    List.ofFn (x ∘ i.succAbove) = (List.ofFn x).eraseIdx i.val := by
  apply List.ext_getElem
  · simp [List.length_eraseIdx, i.isLt]
  · intro j hj hk
    rw [List.getElem_eraseIdx]
    simp only [List.getElem_ofFn,Function.comp_apply]
    split <;> rename_i h <;> simp [Fin.succAbove,Fin.lt_def,h]
theorem tuple_jump_delete {n : ℕ} (x : Fin (n+1) → ℝ) (hx : Function.Injective x) (i : Fin (n+1)) :
    jumpAt (Finset.univ.image x) (x i) * orientation (List.ofFn x) =
      (-1:ℝ)^i.val * orientation (List.ofFn (x ∘ i.succAbove)) := by
  classical
  let xs := List.ofFn x
  let L := xs.take i.val
  let R := xs.drop (i.val+1)
  have il : i.val < xs.length := by simpa [xs] using i.isLt
  have hpart : L++x i::R = xs := by
    have ht : xs[i.val] = x i := by simp only [xs,List.getElem_ofFn]
    rw [←ht]
    exact (congrArg (L++·) (List.getElem_cons_drop il)).trans (List.take_append_drop _ _)
  have hdel : L++R = List.ofFn (x ∘ i.succAbove) := by
    rw [ofFn_skip,List.eraseIdx_eq_take_drop_succ]
  have hnot : x i ∉ L++R := by
    rw [hdel,List.mem_ofFn]
    intro ⟨j,hj⟩
    exact Fin.succAbove_ne _ _ (hx hj)
  have hset : (Finset.univ.image x).erase (x i) = (L++R).toFinset := by
    rw [hdel]; ext z
    simp only [Finset.mem_erase,Finset.mem_image,Finset.mem_univ,true_and,List.mem_toFinset,List.mem_ofFn,Function.comp_apply]
    constructor
    · rintro ⟨hne,j,rfl⟩
      have hji : j ≠ i := fun e => hne (congrArg x e)
      obtain ⟨k,hk⟩ := Fin.exists_succAbove_eq hji
      exact ⟨k,congrArg x hk⟩
    · rintro ⟨j,rfl⟩
      exact ⟨fun e => Fin.succAbove_ne i j (hx e),_,rfl⟩
  have hnod : (L++R).Nodup := by rw [hdel,List.nodup_ofFn]; exact hx.comp (Fin.succAbove_right_injective)
  have hj : jumpAt (Finset.univ.image x) (x i) = parity (x i) (L++R) := by
    unfold jumpAt parity; rw [hset,List.prod_toFinset _ hnod]
  rw [hj,←hdel,←show xs = List.ofFn x by rfl, ←hpart]
  simpa only [L,List.length_take,Nat.min_eq_left il.le] using jump_orientation_cancel L R (x i) hnot
/-- Exact independent-clock deletion integrand, away from the null coincidence
hyperplanes. No unsupported sign, conditional law or normalization assumption. -/
theorem deletion_integrand {n : ℕ} (x : Fin (n+1) → ℝ) (hx : Function.Injective x)
    (hp : ∀ i, 0 ≤ x i) (s : ℝ) (hs : 0<s) :
    clockAvg s (fun t => ∏ j, orient t (x j)) * orientation (List.ofFn x) =
      (-1:ℝ)^(n+1) * orientation (List.ofFn x) +
      2*∑ i, (-1:ℝ)^i.val * Real.exp (-(s*x i)) * orientation (List.ofFn (x ∘ i.succAbove)) := by
  classical
  let S := Finset.univ.image x
  have hsp : ∀ t ∈ S, 0 ≤ t := fun t h => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact hp i
  have h := clock_jumps s hs S hsp
  simp only [S,Finset.prod_image hx.injOn,Finset.sum_image hx.injOn,Finset.card_image_of_injective _ hx,Finset.card_fin] at h
  rw [h,add_mul,mul_assoc,Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have hc := tuple_jump_delete x hx i
  linear_combination Real.exp (-(s*x i))*hc
#print axioms deletion_integrand
end
end Flandrin
