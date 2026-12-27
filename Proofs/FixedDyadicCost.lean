module
public import FixedDyadic

@[expose] public section

/-!
# Uniform cost of the signed dyadic decomposition

A box is encoded by the sign of each coordinate and its integer scale.
The normalizing constant is chosen before the number of cuts and all
truncation parameters.
-/
noncomputable section
namespace Wigner.FixedCount
open Real Finset

theorem signed_box_count {m N A : ℕ} {ι : Type*} [Fintype ι]
    (sign : ι → Fin m → Bool) (scale : ι → Fin m → ℤ)
    (unique : ∀ i j, sign i = sign j → scale i = scale j → i = j)
    (lo : ∀ i j, -(A:ℤ) ≤ scale i j) (hi : ∀ i j, scale i j ≤ N) :
    Fintype.card ι ≤ 4^m * (N+1)^m * (A+1)^m := by
  let code (i : ι) (j : Fin m) : Bool × Fin (N+A+1) :=
    (sign i j, ⟨(scale i j + A).toNat, by have := hi i j; omega⟩)
  have hinj : Function.Injective code := by
    intro i j h
    apply unique i j
    · exact funext fun k => congrArg Prod.fst (congrFun h k)
    · funext k
      have he : (scale i k + A).toNat = (scale j k + A).toNat :=
        congrArg (fun z => z.2.val) (congrFun h k)
      have := lo i k
      have := lo j k
      omega
  refine (Fintype.card_le_of_injective code hinj).trans ?_
  rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin,
    Fintype.card_fin, ← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) _

theorem cost_exp {B : ℝ} (hB : 5 ≤ B) {m : ℕ} (hm : 1 ≤ m) :
    (B*m)^(35*m) ≤ exp ((35 * (1 + log B / log 2)) * m * log (2*m)) := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hB' : 0 < B := by linarith
  have hm0 : 0 < (m:ℝ) := by linarith
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₁ : log B ≤ log B / log 2 * log (2*m) := by
    have := log_le_log (by norm_num : (0:ℝ) < 2) (by linarith : (2:ℝ) ≤ 2*m)
    exact (div_mul_cancel₀ (log B) h₂.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left this (div_nonneg (log_nonneg (by linarith)) h₂.le))
  have h : log (B*m) ≤ (1 + log B/log 2) * log (2*m) := by
    rw [log_mul hB'.ne' hm0.ne', add_mul, one_mul]
    linarith only [h₁, log_le_log hm0 (by linarith : (m:ℝ) ≤ 2*m)]
  rw [← exp_log (pow_pos (mul_pos hB' hm0) (35*m)), log_pow, exp_le_exp]
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left h hm0.le]

/-- The absolute constant depends only on the two constants in the
box estimate. In particular it is independent of the number of rows,
the dimension and the two truncation indices. -/
theorem fixed_dyadic_uniform (C c : ℝ) (hc : 0 < c) :
    ∃ K : ℝ, 0 < K ∧ ∀ m : ℕ, 1 ≤ m → ∀ (b : ℕ → ℝ) (w : ℕ → ℕ → ℝ),
    (∀ N : ℕ, BoxBound m C c ((N:ℝ)+1) (b N)) →
    (∀ N A, 0 ≤ w N A) → (∀ N A, w N A ≤ b N) →
    (∀ N A, w N A ≤ exp (log 2 * (2*m*N-A:ℝ))) →
    ∀ p q : ℕ,
      ∑ N ∈ range p, ∑ A ∈ range q, 4^m * ((N:ℝ)+1)^m * ((A:ℝ)+1)^m * w N A
        ≤ exp (K * m * log (2*m)) := by
  let B := max (max 5 C) (max (30/c) (12/log 2))
  have hB : 5 ≤ B := le_max_of_le_left (le_max_left _ _)
  have hC : C ≤ B := le_max_of_le_left (le_max_right _ _)
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hBc : 30 ≤ c*B := (div_le_iff₀' hc).mp (le_max_of_le_right (le_max_left _ _))
  have hB₂ : 12 ≤ log 2 * B := (div_le_iff₀' h₂).mp (le_max_of_le_right (le_max_right _ _))
  have hlog : 0 < log B := log_pos (by linarith)
  refine ⟨35 * (1 + log B/log 2),by positivity,?_⟩
  intro m hm b w hb hw hw₁ hw₂ p q
  exact (fixed_dyadic_sum hm hB hC hBc hB₂ b w hb hw hw₁ hw₂ p q).trans (cost_exp hB hm)

#print axioms signed_box_count
#print axioms cost_exp
#print axioms fixed_dyadic_uniform
end Wigner.FixedCount
