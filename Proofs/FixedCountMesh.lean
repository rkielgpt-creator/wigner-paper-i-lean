module
public import FixedCountPartition

@[expose] public section

/-! # Quantitative interval length and oscillation scales -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open Real Radial

structure Mesh (m : ℕ) (R h : ℝ) where
  N : ℕ
  d : ℝ
  L : ℝ
  hd : 0 < d
  hL : 0 < L
  cover : 1 ≤ N*d
  phase : 72 * (exp h*d) ≤ cutoff h / 2
  weight : (1 + 2*m * (exp h)^2)*d ≤ exp (-h)
  frequency : L^3 ≤ R^3 * (cutoff h/2)
  cost : (N:ℝ) * (22/L) ≤ exp (-h)

def threshold : ℝ := 10000 * 20010002^4

theorem threshold_ge : 1 ≤ threshold := by unfold threshold;norm_num

theorem log_large {R h : ℝ} (hh : threshold ≤ h) (he : log R = h^5-1) :
    5000 * (budget h)^4 ≤ log R := by
  have h₀ := threshold_ge.trans hh
  have h₁ := mul_le_mul_of_nonneg_right hh (show 0 ≤ h^4 from by positivity)
  have h₂ := one_le_pow₀ h₀ (n := 4)
  unfold threshold at h₁
  unfold budget
  linarith only [he,h₁,h₂]

theorem mesh_exists {m : ℕ} {R h : ℝ} (hh : threshold ≤ h)
    (hm : (m:ℝ) ≤ h) (hR : 0 < R) (he : log R = h^5-1) :
    Nonempty (Mesh m R h) := by
  let X := (budget h)^4
  let N := ⌈exp (2000*X)⌉₊
  have h₀ := threshold_ge.trans hh
  have h₁ : h ≤ X := (budget_bounds h₀).2.trans
    (le_self_pow₀ (budget_bounds h₀).1 (by decide : (4:ℕ) ≠ 0))
  have h₂ : 1 ≤ X := h₀.trans h₁
  have h₃ : 5000*X ≤ log R := log_large hh he
  have hk : (N:ℝ) ≤ 2 * exp (2000*X) := by
    apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    linarith only [one_le_exp_iff.mpr (by linarith : 0 ≤ 2000*X)]
  refine ⟨⟨N,exp (-2000*X),exp (3000*X),exp_pos _,exp_pos _,?_,?_,?_,?_,?_⟩⟩
  · rw [neg_mul,exp_neg,← div_eq_mul_inv,one_le_div (exp_pos _)]
    exact Nat.le_ceil _
  · change _ ≤ exp (-1000*X)/2
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2),← exp_add]
    rw [show 72 * exp (h+-2000*X) * 2 = 144 * exp (h+-2000*X) by ring]
    have h₄ : 144 ≤ exp 144 := by linarith [add_one_le_exp 144]
    refine (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp]
    linarith
  · have h₄ : 1 + 2*(m:ℝ) * (exp h)^2 ≤ exp (5*h) := by
      have h₅ : 1 ≤ (exp h)^2 := one_le_pow₀ (one_le_exp_iff.mpr (by linarith))
      calc
        _ ≤ (1+2*(m:ℝ)) * (exp h)^2 := by linarith
        _ ≤ exp (3*h) * (exp h)^2 := mul_le_mul_of_nonneg_right
          (by linarith [add_one_le_exp (3*h)]) (sq_nonneg _)
        _ = _ := by rw [sq,← exp_add,← exp_add];congr 1;ring
    refine (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp];linarith
  · change _ ≤ R^3 * (exp (-1000*X) / 2)
    rw [← mul_div_assoc,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have ht : (2:ℝ) ≤ exp 2 := by linarith [add_one_le_exp 2]
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [← exp_log hR,← exp_natCast_mul,← exp_natCast_mul,← exp_add,← exp_add,exp_le_exp]
    push_cast
    linarith
  · refine (mul_le_mul_of_nonneg_right hk (by positivity)).trans ?_
    rw [← mul_div_assoc,div_le_iff₀ (exp_pos _),← exp_add]
    rw [show 2 * exp (2000*X) * 22 = 44 * exp (2000*X) by ring]
    have h₄ : 44 ≤ exp 44 := by linarith [add_one_le_exp 44]
    refine (mul_le_mul_of_nonneg_right h₄ (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp];linarith

#print axioms mesh_exists
end Flandrin.FixedCount.Oscillation
