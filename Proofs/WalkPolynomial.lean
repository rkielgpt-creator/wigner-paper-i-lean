module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
The polynomial comparison used by the walk test in the bounded planar chapter.
An integrating factor handles the whole negative half-line without an assumption
that the spectrum is positive. The parameter d denotes the inclusive degree.
-/

noncomputable section
open Finset Real
namespace Wigner.Walk

def taylor (d : ℕ) (x : ℝ) : ℝ := ∑ k ∈ range (d+1), x^k / (k.factorial : ℝ)

@[simp] theorem taylor_zero (d : ℕ) : taylor d 0 = 1 := by
  induction d with
  | zero => simp [taylor]
  | succ d ih => simpa [taylor, sum_range_succ] using ih

theorem taylor_succ (d : ℕ) (x : ℝ) :
    taylor (d+1) x = taylor d x + x^(d+1) / ((d+1).factorial : ℝ) :=
  sum_range_succ _ _

theorem hasDerivAt_taylor (d : ℕ) (x : ℝ) :
    HasDerivAt (taylor (d+1)) (taylor d x) x := by
  have hterm (k : ℕ) :
      HasDerivAt (fun y : ℝ => y^(k+1) / ((k+1).factorial : ℝ))
        (x^k / (k.factorial : ℝ)) x := by
    convert (hasDerivAt_pow (k+1) x).div_const ((k+1).factorial : ℝ) using 1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.add_sub_cancel]
    have hp : (0 : ℝ) < ↑(k + 1 : ℕ) := by positivity
    field_simp
  induction d with
  | zero =>
    rw [show taylor (0+1) = fun y => taylor 0 y + y^(0+1) / ((0+1).factorial : ℝ) from funext (taylor_succ 0)]
    simpa [taylor, sum_range_succ] using (hterm 0).const_add 1
  | succ d ih =>
    rw [show taylor (d+1+1) = fun y => taylor (d+1) y + y^(d+1+1) /
        ((d+1+1).factorial : ℝ) from funext (taylor_succ (d+1)), taylor_succ d x]
    exact ih.add (hterm (d+1))

theorem hasDerivAt_weighted (d : ℕ) (x : ℝ) :
    HasDerivAt (fun y => exp (-y) * taylor d y)
      (-(exp (-x) * x^d / (d.factorial : ℝ))) x := by
  have he := (hasDerivAt_id' x).neg.exp
  cases d with
  | zero => simpa [taylor] using he
  | succ d =>
    convert he.mul (hasDerivAt_taylor d x) using 1
    change _ = exp (-x) * (-1) * taylor (d+1) x + exp (-x) * taylor d x
    rw [taylor_succ]
    ring

theorem even_pos (m : ℕ) (x : ℝ) : 0 < taylor (2*m) x := by
  rcases le_total 0 x with h | h
  · exact sum_pos' (fun i _ => by positivity)
      ⟨0, mem_range.mpr (Nat.succ_pos _), by simp⟩
  have hm : Antitone (fun y => exp (-y) * taylor (2*m) y) := by
    apply antitone_of_deriv_nonpos (fun y => (hasDerivAt_weighted _ y).differentiableAt)
    intro y
    rw [(hasDerivAt_weighted (2*m) y).deriv, pow_mul]
    exact neg_nonpos.mpr (by positivity)
  have ht : 1 ≤ exp (-x) * taylor (2*m) x := by simpa using hm h
  exact pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one ht) (exp_pos _).le

theorem odd_strictMono (m : ℕ) : StrictMono (taylor (2*m+1)) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_taylor (2*m)) (even_pos m)

theorem odd_le_exp (m : ℕ) (x : ℝ) : taylor (2*m+1) x ≤ exp x := by
  rcases le_total 0 x with h | h
  · exact Real.sum_le_exp_of_nonneg h _
  have hm : MonotoneOn (fun y => exp (-y) * taylor (2*m+1) y) (Set.Iic 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Iic _)
      (fun y _ => (hasDerivAt_weighted (2*m+1) y).continuousAt.continuousWithinAt)
      (f' := fun y => -(exp (-y) * y^(2*m+1) / ((2*m+1).factorial : ℝ)))
      (fun y _ => (hasDerivAt_weighted (2*m+1) y).hasDerivWithinAt) ?_
    intro y hy
    have hny : y ≤ 0 := interior_subset hy
    rw [pow_succ, pow_mul]
    exact neg_nonneg.mpr (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hny)) (by positivity))
  have ht : (exp x)⁻¹ * taylor (2*m+1) x ≤ 1 := by
    simpa [Real.exp_neg] using hm h (Set.mem_Iic.mpr le_rfl) h
  simpa using (inv_mul_le_iff₀ (exp_pos x)).mp ht

#print axioms odd_strictMono
#print axioms odd_le_exp

end Wigner.Walk
