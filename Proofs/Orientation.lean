module
public import Law
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
noncomputable section
theorem orient_swap (x y : ℝ) : orient x y = -orient y x := by
  rcases lt_trichotomy x y with h|h|h <;> simp [orient,h,not_lt_of_gt,eq_comm]
theorem orient_sq {x y : ℝ} (h : x ≠ y) : orient x y * orient x y = 1 := by
  rcases lt_or_gt_of_ne h with h|h <;> simp [orient,h,not_lt_of_gt]
theorem parity_sq (x : ℝ) (L : List ℝ) (hx : x ∉ L) : parity x L * parity x L = 1 := by
  induction L with
  | nil => simp [parity]
  | cons y L ih =>
    simp only [List.mem_cons,not_or] at hx
    simp only [parity,List.map_cons,List.prod_cons]
    change (orient x y * parity x L) * (orient x y * parity x L) = 1
    linear_combination (parity x L)^2 * (orient_sq hx.1) + (ih hx.2)
theorem parity_append (x : ℝ) (L R : List ℝ) : parity x (L++R) = parity x L * parity x R := by
  simp [parity]
theorem parity_insert (y : ℝ) (L R : List ℝ) (x : ℝ) :
    parity y (L ++ x :: R) = orient y x * parity y (L ++ R) := by
  simp [parity,mul_left_comm]
/-- With the front insertion convention, multiplying a crossing jump by the
old orientation cancels every interaction of x, leaving (-1)^{#earlier clocks}. -/
theorem jump_orientation_cancel (L R : List ℝ) (x : ℝ) (hx : x ∉ L++R) :
    parity x (L++R) * orientation (L++x::R) = (-1:ℝ)^L.length * orientation (L++R) := by
  induction L with
  | nil =>
    simp only [List.nil_append,List.length_nil,pow_zero,one_mul,orientation_cons]
    rw [←mul_assoc,parity_sq _ _ (by simpa using hx),one_mul]
  | cons y L ih =>
    have hy : x ≠ y := by intro h; exact hx (by simp [h])
    have hx' : x ∉ L ++ R := fun h => hx (by simp [h])
    have ho := orient_sq hy
    have hs := orient_swap y x
    have hi := ih hx'
    change (orient x y * parity x (L++R)) * (parity y (L++x::R) * orientation (L++x::R)) =
      (-1:ℝ)^(L.length+1) * (parity y (L++R)*orientation (L++R))
    rw [parity_insert,pow_succ,hs]
    linear_combination -(orient x y)^2 * parity y (L++R) * hi -
      ((-1:ℝ)^L.length * (parity y (L++R)*orientation (L++R))) * ho
#print axioms jump_orientation_cancel
end
end Flandrin
