module
public import AngularDecayRelative
public import QuadratureTail

@[expose] public section

/-!
The Schur estimate on finite Hermite expansions. The weights are the
actual exterior masses. A geometric bound controls a matrix after its
high-high block has been removed.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Real Set MeasureTheory Filter Wigner.Fock

variable {q : ℝ}

/-- The two half rows are each bounded by the same geometric series. -/
theorem geometric_row (hq : 0 ≤ q) (h₁ : q < 1) (s : Finset ℕ) (m : ℕ) :
    (∑ n ∈ s, q ^ ((n : ℤ) - m).natAbs) ≤ 2 * (1 - q)⁻¹ := by
  let d (n : ℕ) := ((n : ℤ) - m).natAbs
  have h (t : Finset ℕ) (ht : InjOn d ↑t) :
      (∑ n ∈ t, q ^ d n) ≤ (1 - q)⁻¹ := by
    rw [← Finset.sum_image (f := fun k => q ^ k) ht]
    exact sum_le_hasSum _ (fun _ _ => by positivity) (hasSum_geometric_of_lt_one hq h₁)
  rw [← Finset.sum_filter_add_sum_filter_not s (fun n => n ≤ m), two_mul]
  apply add_le_add
  · apply h
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    unfold d at hab
    omega
  · apply h
    intro a ha b hb hab
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    unfold d at hab
    omega

private lemma schur_row (hq : 0 ≤ q) (h₁ : q < 1) (s : Finset ℕ) (u : ℕ → ℝ) :
    (∑ m ∈ s, ∑ n ∈ s, q ^ ((n : ℤ) - m).natAbs * u m ^ 2) ≤
      2 * (1 - q)⁻¹ * ∑ m ∈ s, u m ^ 2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (geometric_row hq h₁ s m) (sq_nonneg _)

/-- The full double sum is bounded by a single diagonal sum. -/
theorem geometric_schur (hq : 0 ≤ q) (h₁ : q < 1) (s : Finset ℕ) (u : ℕ → ℝ) :
    (∑ m ∈ s, ∑ n ∈ s, q ^ ((n : ℤ) - m).natAbs * (u m * u n)) ≤
      2 * (1 - q)⁻¹ * ∑ m ∈ s, u m ^ 2 := by
  have hrow := schur_row hq h₁ s u
  have hcol : (∑ m ∈ s, ∑ n ∈ s, q ^ ((n : ℤ) - m).natAbs * u n ^ 2) ≤
      2 * (1 - q)⁻¹ * ∑ m ∈ s, u m ^ 2 := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) hrow
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro m _
    rw [show ((n : ℤ) - m).natAbs = ((m : ℤ) - n).natAbs by omega]
  apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 by norm_num)).mp
  rw [two_mul (2 * (1 - q)⁻¹ * _)]
  refine le_trans ?_ (add_le_add hrow hcol)
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro m _
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  rw [← mul_add, mul_left_comm (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith [sq_nonneg (u m - u n)]

/-- Schur's bound for a complex matrix sum, with a common envelope. -/
theorem schur_sum {B : ℝ} (hB : 0 ≤ B) (hq : 0 ≤ q) (h₁ : q < 1)
    (s : Finset ℕ) (u : ℕ → ℝ) (E : ℕ → ℕ → ℂ)
    (hE : ∀ m n, ‖E m n‖ ≤ B * (q ^ ((n : ℤ) - m).natAbs * (u m * u n))) :
    ‖∑ m ∈ s, ∑ n ∈ s, E m n‖ ≤ B * (2 * (1 - q)⁻¹ * ∑ m ∈ s, u m ^ 2) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (geometric_schur hq h₁ s u) hB)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
  rw [Finset.mul_sum]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hE m n)

#print axioms geometric_row
#print axioms geometric_schur
#print axioms schur_sum

end Wigner.Strip.Interior
