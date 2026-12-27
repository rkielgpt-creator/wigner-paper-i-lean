module
public import WalkPolynomial

@[expose] public section

/-!
# The signed remainder in the planar walk test

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 138-145 at 50318aed. Use the derivative computation of
WalkPolynomial to obtain the Lagrange witness by Cauchy's mean value theorem.
-/
noncomputable section
namespace Wigner.Walk
open Real Set Finset

theorem exp_walk_remainder (d : ℕ) (x : ℝ) :
    ∃ t ∈ Ioo (0:ℝ) 1, exp x - taylor d x =
      exp (t*x) * x^(d+1) / ((d+1).factorial : ℝ) := by
  let F := fun t : ℝ => exp x * (exp (-(x*t)) * taylor d (x*t))
  let D := fun t : ℝ => -(exp ((1-t)*x) * x^(d+1) / (d.factorial : ℝ)) * t^d
  have hd (t : ℝ) : HasDerivAt F (D t) t := by
    have ht := ((hasDerivAt_weighted d (x*t)).comp t
      ((hasDerivAt_id' t).const_mul x)).const_mul (exp x)
    convert ht using 1
    · rfl
    unfold D
    rw [show (1-t)*x = x + -(x*t) by ring, exp_add, mul_pow, pow_succ]
    ring
  obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F D zero_lt_one
    (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => hd t)
    (fun t : ℝ => t^(d+1)) (fun t => ((d+1:ℕ) : ℝ) * t^d)
    (continuous_pow _).continuousOn (fun t _ => hasDerivAt_pow _ _)
  have hf : F 1 = taylor d x := by
    simp only [F, mul_one, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  rw [one_pow, zero_pow (Nat.succ_ne_zero d), sub_zero, one_mul, hf,
    show F 0 = exp x by simp [F]] at he
  unfold D at he
  rw [← mul_assoc (taylor d x - exp x)] at he
  have h := mul_right_cancel₀ (pow_ne_zero d ht.1.ne') he
  refine ⟨1-t, ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩, ?_⟩
  rw [Nat.factorial_succ, Nat.cast_mul]
  have hp : 0 < ((d+1:ℕ) : ℝ) := by positivity
  field_simp at h ⊢
  linarith

theorem walk_signed_comparison (m : ℕ) :
    (∀ x : ℝ, 0 < taylor (2*m) x) ∧ StrictMono (taylor (2*m+1)) ∧
      ∀ x : ℝ, taylor (2*m+1) x ≤ exp x := by
  have hpos (x : ℝ) : 0 < taylor (2*m) x := by
    rcases le_total 0 x with h | h
    · exact sum_pos' (fun i _ => by positivity)
        ⟨0, mem_range.mpr (Nat.succ_pos _), by simp⟩
    obtain ⟨t,_,he⟩ := exp_walk_remainder (2*m) x
    have hs : x^(2*m+1) ≤ 0 := by
      rw [pow_succ, pow_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    exact (exp_pos x).trans_le (sub_nonpos.mp (he.trans_le
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (exp_pos _).le hs) (by positivity))))
  refine ⟨hpos, strictMono_of_hasDerivAt_pos (hasDerivAt_taylor (2*m)) hpos, fun x => ?_⟩
  obtain ⟨t,_,he⟩ := exp_walk_remainder (2*m+1) x
  apply sub_nonneg.mp
  rw [he, show 2*m+1+1 = 2*(m+1) by ring, pow_mul]
  positivity

#print axioms exp_walk_remainder
#print axioms walk_signed_comparison
end Wigner.Walk
