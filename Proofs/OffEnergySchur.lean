module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Log

@[expose] public section

/-! The five neighboring energy bands are controlled by the input
estimate. The remaining rows and columns are summable geometrically. -/

noncomputable section
namespace Flandrin.Graph
open Finset

def blockCost (B C c : ℝ) : ℝ := 5*B + C*(1-Real.exp (-c))⁻¹

def blockMajor (B C c : ℝ) (i j : ℕ) : ℝ :=
  (if i ≤ j+2 ∧ j ≤ i+2 then B else 0) + C * Real.exp (-c * max ((2:ℝ)^i) ((2:ℝ)^j))

variable {B C c : ℝ}

theorem blockMajor_comm (B C c : ℝ) (i j : ℕ) :
    blockMajor B C c i j = blockMajor B C c j i := by
  unfold blockMajor
  simp only [and_comm,max_comm]

theorem blockMajor_nonneg (hB : 0 ≤ B) (hC : 0 ≤ C) (c : ℝ) (i j : ℕ) :
    0 ≤ blockMajor B C c i j := by
  unfold blockMajor
  split <;> positivity

theorem blockMajor_row (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c)
    (i : ℕ) (s : Finset ℕ) : ∑ j ∈ s, blockMajor B C c i j ≤ blockCost B C c := by
  unfold blockMajor blockCost
  rw [sum_add_distrib,← sum_filter,← mul_sum]
  apply add_le_add
  · have hsub : (s.filter (fun j => i ≤ j+2 ∧ j ≤ i+2)) ⊆ Icc (i-2) (i+2) := by
      intro j hj
      have h := (mem_filter.mp hj).2
      rw [mem_Icc]
      omega
    have hcard := card_le_card hsub
    rw [Nat.card_Icc] at hcard
    rw [sum_const,nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ hB
    exact_mod_cast (show (s.filter (fun j => i ≤ j+2 ∧ j ≤ i+2)).card ≤ 5 by omega)
  · apply mul_le_mul_of_nonneg_left _ hC
    have hsum := hasSum_geometric_of_lt_one (Real.exp_pos (-c)).le
      (Real.exp_lt_one_iff.mpr (by linarith))
    refine (sum_le_sum (g := fun j => Real.exp (-c)^j) ?_).trans
      ((hsum.summable.sum_le_tsum s (by intros; positivity)).trans_eq hsum.tsum_eq)
    intro j _
    rw [← Real.exp_natCast_mul,Real.exp_le_exp,mul_comm (j:ℝ)]
    apply mul_le_mul_of_nonpos_left _ (by linarith)
    exact (show (j:ℝ) ≤ (2:ℝ)^j by
      exact_mod_cast (Nat.lt_two_pow_self (n := j)).le).trans (le_max_right _ _)

theorem separated_band {i j : ℕ} (h : ¬ (i ≤ j+2 ∧ j ≤ i+2)) :
    8 * min ((2:ℝ)^i) ((2:ℝ)^j) ≤ max ((2:ℝ)^i) ((2:ℝ)^j) := by
  have hs {p q : ℕ} (hp : p+3 ≤ q) : 8*(2:ℝ)^p ≤ (2:ℝ)^q := by
    have he := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hp
    rw [pow_add] at he
    norm_num at he
    linarith
  rcases le_total i j with h' | h'
  · exact (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num : (0:ℝ) ≤ 8)).trans
      ((hs (show i+3 ≤ j by omega)).trans (le_max_right _ _))
  · exact (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num : (0:ℝ) ≤ 8)).trans
      ((hs (show j+3 ≤ i by omega)).trans (le_max_left _ _))

private theorem blockMajor_diag (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c)
    (s t : Finset ℕ) (u : ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, blockMajor B C c i j * u i^2 ≤
      blockCost B C c * ∑ i ∈ s, u i^2 := by
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (blockMajor_row hB hC hc i t) (sq_nonneg _)

theorem blockMajor_sum (hB : 0 ≤ B) (hC : 0 ≤ C) (hc : 0 < c)
    (s t : Finset ℕ) (u v : ℕ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ t, blockMajor B C c i j * (u i * v j) ≤
      blockCost B C c * ((∑ i ∈ s, u i^2) + ∑ j ∈ t, v j^2) / 2 := by
  have hu := blockMajor_diag hB hC hc s t u
  have hv := blockMajor_diag hB hC hc t s v
  rw [sum_comm] at hv
  have h : ∀ i j, blockMajor B C c i j * (u i * v j) ≤
      (blockMajor B C c i j * u i^2 + blockMajor B C c j i * v j^2)/2 := by
    intro i j
    rw [blockMajor_comm B C c j i]
    nlinarith only [mul_nonneg (blockMajor_nonneg hB hC c i j) (sq_nonneg (u i - v j))]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => h i j).trans ?_
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  simp only [← sum_mul] at hu
  rw [mul_add]
  exact mul_le_mul_of_nonneg_right (add_le_add hu hv) (by norm_num)

#print axioms blockMajor_row
#print axioms separated_band
#print axioms blockMajor_sum
end Flandrin.Graph
