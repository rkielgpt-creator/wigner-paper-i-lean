module
public import Allpass
public import Mathlib.Basic.Real.Sign

@[expose] public section

/-!
# Clock insertion for the causal cascade

Lemma 2.3 (`lem:parity`) of the integrated manuscript. The labeled-clock
form below uses the original orientation in both numerator and denominator.
The ordered chamber change of variables is separate.
-/

namespace Flandrin

/-- The printed sign convention includes zero at a tie. -/
theorem orient_eq_sign (t x : ℝ) : orient t x = Real.sign (t - x) := by
  rcases lt_trichotomy t x with h | rfl | h
  · simp [orient, h, h.not_gt, Real.sign_of_neg (sub_neg.mpr h)]
  · simp [orient]
  · simp [orient, h, Real.sign_of_pos (sub_pos.mpr h)]

/-- The denominator is nonzero for every labeling, including the empty one. -/
theorem Zclock_ne_zero {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) : Zclock a ≠ 0 := by
  rw [Zclock_eq_product a ha hd]
  apply Zprod_positive_ne _ _ (List.nodup_ofFn.mpr hd)
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact ha i

/-- Pointwise parity identity for distinct positive rates, including t = 0. -/
theorem cascade_eq_parity {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 < a i)
    (hd : Function.Injective a) (t : ℝ) (ht : 0 ≤ t) :
    cascade n a t = Zparity a t / Zclock a := by
  cases n with
  | zero =>
    let _ := expVector_prob a ha
    simp [cascade_rec_zero, Zparity, Zclock, List.ofFn_zero, orientation_nil]
  | succ n =>
    rw [cascade_distinct_eq a ha hd, setWave_simple a ha hd, simpleWave_clock a ha hd t ht]

#print axioms orient_eq_sign
#print axioms Zclock_ne_zero
#print axioms cascade_eq_parity

end Flandrin
