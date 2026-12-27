module
public import OpposingSmallBlock
public import Mathlib.Analysis.SpecificLimits.Basic

@[expose] public section

/-! The original Cartesian prefactor is O(λ μ) with μ=λη.
Retaining η permits direct geometric summation at order three.
The indices start at the smallest λ and largest η. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small

def dyadic (p : ℕ × ℕ) := (1/2:ℝ)^p.1 * (1/2:ℝ)^p.2

theorem dyadic_sum : Summable dyadic := by
  have h := summable_geometric_of_lt_one (r := 1/2) (by norm_num) (by norm_num)
  exact h.mul_of_nonneg h (fun _ => by dsimp; positivity) (fun _ => by dsimp; positivity)

theorem dyadic_value : (∑' p, dyadic p) = 4 := by
  have e : (∑' k : ℕ, (1/2:ℝ)^k) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  rw [dyadic_sum.tsum_prod]
  simp only [dyadic,tsum_mul_left,tsum_mul_right,e]
  norm_num

theorem cubic_gain {L : ℝ} {j : ℕ} (h : (2:ℝ)^j ≤ L) :
    L^2 * L^(-(3:ℤ)) ≤ (1/2:ℝ)^j := by
  have hp : 0 < L := lt_of_lt_of_le (by positivity) h
  have hi := one_div_le_one_div_of_le (by positivity) h
  rw [zpow_neg, show L^(3:ℤ) = L^3 by norm_num]
  calc
    _ = 1/L := by field_simp
    _ ≤ _ := by simpa only [one_div,inv_pow] using hi

theorem finite_shell_sum {E : Type*} [NormedAddCommGroup E]
    (S : Finset (ℕ × ℕ)) (T : ℕ × ℕ → E) {C : ℝ} (hC : 0 ≤ C)
    (L : ℕ → ℝ) (hL : ∀ j, (2:ℝ)^j ≤ L j)
    (h : ∀ p ∈ S, ‖T p‖ ≤ C * (1/2:ℝ)^p.2 * ((L p.1)^2 * (L p.1)^(-(3:ℤ)))) :
    ‖∑ p ∈ S, T p‖ ≤ 4*C := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ p ∈ S, C * dyadic p := by
      refine Finset.sum_le_sum (fun p hp => (h p hp).trans ?_)
      exact (mul_le_mul_of_nonneg_left (cubic_gain (hL p.1)) (by positivity)).trans_eq
        (by unfold dyadic; ring)
    _ ≤ ∑' p, C * dyadic p :=
      (dyadic_sum.mul_left C).sum_le_tsum S (fun _ _ => by unfold dyadic; positivity)
    _ = 4*C := by rw [tsum_mul_left,dyadic_value,mul_comm]

#print axioms finite_shell_sum
end Flandrin.OpposingCutoff.Small
