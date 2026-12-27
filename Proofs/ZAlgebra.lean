module
public import Partial
public import Orientation
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Finset
open scoped BigOperators
noncomputable section
def dGap (x y : ℝ) := (y-x)/(y+x)
def gapRow (s : ℝ) (L : List ℝ) := (L.map (dGap s)).prod
def Zprod : List ℝ → ℝ :=
  List.rec (motive := fun _ => ℝ) 1 (fun a L prev => gapRow a L * prev)
theorem Zprod_nil : Zprod [] = 1 := rfl
theorem Zprod_cons (a : ℝ) (L : List ℝ) : Zprod (a :: L) = gapRow a L * Zprod L := rfl
theorem Zprod_positive_ne (L : List ℝ) (hp : ∀ x ∈ L,0<x) (hd : L.Nodup) : Zprod L ≠ 0 := by
  induction L with
  | nil => simp [Zprod_nil]
  | cons x L ih =>
    rw [List.nodup_cons] at hd
    have hx := hp x (List.mem_cons_self)
    apply mul_ne_zero _ (ih (fun i hi => hp i (List.mem_cons_of_mem _ hi)) hd.2)
    apply List.prod_ne_zero
    intro h
    obtain ⟨y,hy,he⟩ := List.mem_map.mp h
    have hyx : y ≠ x := fun e => hd.1 (e ▸ hy)
    exact (div_ne_zero (sub_ne_zero.mpr hyx) (add_pos (hp _ (List.mem_cons_of_mem _ hy)) hx).ne') he
theorem gapRow_append (s : ℝ) (L R : List ℝ) : gapRow s (L++R) = gapRow s L*gapRow s R := by
  simp [gapRow]
theorem product_delete (L R : List ℝ) (u : ℝ) :
    Zprod (L++u::R) = Zprod (L++R) * (L.map (fun y => dGap y u)).prod * gapRow u R := by
  induction L with
  | nil => simp [Zprod_cons,mul_comm]
  | cons x L ih =>
    change gapRow x (L++u::R)*Zprod (L++u::R) =
      gapRow x (L++R)*Zprod (L++R)*(dGap x u*(L.map (fun y => dGap y u)).prod)*gapRow u R
    rw [ih,gapRow_append,gapRow_append]
    change (_*(dGap x u * gapRow x R)) * _ = _
    ring
theorem gap_cancel (s : ℝ) (L : List ℝ) (hp : 0<s) (hL : ∀ y ∈ L,0<y) (hs : s ∉ L) :
    gapRow s L * (L.map (fun y => (y+s)/(y-s))).prod = 1 := by
  induction L with
  | nil => simp [gapRow]
  | cons y L ih =>
    have hy : y ≠ s := by intro h; exact hs (by simp [h])
    have H := ih (fun x hx => hL _ (List.mem_cons_of_mem _ hx)) (fun h => hs (List.mem_cons_of_mem _ h))
    have hh : dGap s y*((y+s)/(y-s))=1 := by
      unfold dGap; field_simp [sub_ne_zero.mpr hy,(add_pos (hL _ List.mem_cons_self) hp).ne']
    change (dGap s y*gapRow s L)*(((y+s)/(y-s))*(L.map (fun v => (v+s)/(v-s))).prod)=1
    linear_combination gapRow s L*(L.map (fun v => (v+s)/(v-s))).prod*hh + H
theorem gap_right_sign (L : List ℝ) (u : ℝ) :
    (L.map (fun y => dGap y u)).prod = (-1:ℝ)^L.length * gapRow u L := by
  induction L with
  | nil => simp [gapRow]
  | cons y L ih =>
    have hg : dGap y u = -dGap u y := by unfold dGap; rw [add_comm u y,←neg_div,neg_sub]
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ]
    rw [ih,hg]
    change _ = _*(dGap u y * gapRow u L)
    ring
theorem fraction_delete (L R : List ℝ) (u : ℝ) (hu : 0<u) (hL : ∀ y ∈ L++R,0<y)
    (h : u ∉ L++R) :
    Zprod (L++u::R) * ((L++R).map (fun y => (y+u)/(y-u))).prod =
      (-1:ℝ)^L.length * Zprod (L++R) := by
  rw [product_delete,List.map_append,List.prod_append]
  have hsg := gap_right_sign L u
  have h1 := gap_cancel u L hu (fun y hy => hL _ (List.mem_append_left _ hy)) (fun ht => h (List.mem_append_left _ ht))
  have h2 := gap_cancel u R hu (fun y hy => hL _ (List.mem_append_right _ hy)) (fun ht => h (List.mem_append_right _ ht))
  rw [hsg]
  linear_combination Zprod (L++R)*(-1:ℝ)^L.length * (gapRow u R * (R.map (fun v => (v+u)/(v-u))).prod) * h1 +
    Zprod (L++R)*(-1:ℝ)^L.length * h2
#print axioms fraction_delete
end
end Flandrin
