module
public import FixedReindex
public import FixedOperator
@[expose] public section

/-! The same scalar constant works for every subfamily. We take the
logarithm only at positive integer sizes. The empty family contributes
the scalar 1. -/
noncomputable section
namespace Flandrin.FixedCount
open Difference Real

def UniformNormalBound (K : ℝ) : Prop :=
  ∀ (ρ : Type) [Fintype ρ] (m : ℕ),
    NormalBound (Fin (m+1)) ρ (exp (K * ((m:ℝ)+1) * log (2*((m:ℝ)+1))))

def fixedCost (K : ℝ) (m : ℕ) := exp (K * m * log (2*(m:ℝ)))

theorem uniform_scalar {K : ℝ} (hn : UniformNormalBound K)
    (ι : Type*) [Fintype ι] (ρ : Type) [Fintype ρ]
    (m : ℕ) (hm : 1 ≤ m) (hle : Fintype.card ι ≤ m) :
    ScalarEstimate ι ρ (fixedCost (max K 0) m) := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  cases he : Fintype.card ι with
  | zero =>
    let :=  Fintype.card_eq_zero_iff.mp he
    exact scalar_empty (by
      apply Real.one_le_exp
      exact mul_nonneg (by positivity) (Real.log_nonneg (by linarith)))
  | succ n =>
    have hnm : (n:ℝ)+1 ≤ m := by exact_mod_cast he ▸ hle
    have hn' : 0 ≤ log (2*((n:ℝ)+1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    have hd : exp (K * ((n:ℝ)+1) * log (2*((n:ℝ)+1))) ≤ fixedCost (max K 0) m := by
      unfold fixedCost
      apply Real.exp_le_exp.mpr
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left K 0) (by positivity)) hn').trans (by
          gcongr)
    apply scalar_reindex (Fintype.equivFinOfCardEq he).symm
    intro T a E ε U h₁ h₂ ht hb ha hE hε hU θ
    exact (scalar_of_normal (hn ρ n) T a E ε U h₁ h₂ ht hb ha hE hε hU θ).trans hd

theorem boolean_cost {m : ℕ} (hm : 1 ≤ m) (K : ℝ) :
    4^m * fixedCost K m ≤ fixedCost (K+2) m := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hl := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ) ≤ 2*m)
  have h4 : (4:ℝ)^m = exp (2 * m * log 2) := by
    rw [show 2 * (m:ℝ) * log 2 = m * (log 2 + log 2) by ring,Real.exp_natCast_mul,
      Real.exp_add,Real.exp_log (by norm_num : (0:ℝ)<2)]
    norm_num
  rw [h4,fixedCost,← Real.exp_add,fixedCost]
  apply Real.exp_le_exp.mpr
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) m)]

#print axioms uniform_scalar
#print axioms boolean_cost
end Flandrin.FixedCount
