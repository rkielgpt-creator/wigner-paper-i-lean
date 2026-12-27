module
public import Condition
public import ZAlgebra
public import Insertion

@[expose] public section
namespace Flandrin
open Finset
open scoped BigOperators
noncomputable section
theorem tuple_fraction_drop {n : ℕ} (x : Fin (n+1) → ℝ) (hx : Function.Injective x)
    (hp : ∀ j, 0 < x j) (i : Fin (n+1)) :
    Zprod (List.ofFn x) * (∏ y ∈ (Finset.univ.image x).erase (x i), (y+x i)/(y-x i)) =
      (-1:ℝ)^i.val * Zprod (List.ofFn (x ∘ i.succAbove)) := by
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
  have hlpos : ∀ y ∈ L++R, 0<y := by
    rw [hdel]; intro y hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact hp _
  rw [hset,List.prod_toFinset _ hnod,←hdel,←show xs = List.ofFn x by rfl,←hpart]
  simpa only [L,List.length_take,Nat.min_eq_left il.le] using fraction_delete L R (x i) (hp i) hlpos hnot
theorem tuple_product_rec {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i, 0<a i)
    (hd : Function.Injective a) (s : ℝ) (hs : 0<s) :
    Zprod (s :: List.ofFn a) = (-1:ℝ)^(n+1)*Zprod (List.ofFn a) +
    2 * ∑ i, (-1:ℝ)^i.val * (a i/(s+a i)) * Zprod (List.ofFn (a ∘ i.succAbove)) := by
  classical
  let S := Finset.univ.image a
  have hp : ∀ t ∈ S, 0<t := fun t h => by obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h; exact ha i
  have H := allpass_insertion S s hs hp
  simp only [S,Finset.prod_image hd.injOn,Finset.sum_image hd.injOn,card_image_of_injective _ hd,card_fin] at H
  simp only [Zprod_cons,gapRow,List.map_ofFn,List.prod_ofFn,Function.comp_apply,dGap]
  rw [H,add_mul,mul_assoc,Finset.sum_mul]
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  have h := tuple_fraction_drop a hd ha i
  linear_combination (a i/(s+a i)) * h
#print axioms tuple_product_rec
end
end Flandrin
