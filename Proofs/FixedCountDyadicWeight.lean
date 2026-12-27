module
public import FixedCountRectangles
public import FixedCountClasses
public import FixedCountDecay

@[expose] public section

/-! Combine the two independent bounds on each actual clipped rectangle.
The oscillatory estimate uses a largest high coordinate. The first
difference controls a deepest low coordinate. -/
noncomputable section
namespace Flandrin.FixedCount.Difference.Dyadic
open Set MeasureTheory Oscillator Real

def penalty (k N a : ℕ) : ℝ := exp (log 2 * (2*k*N-a : ℝ))
def weight (k N a : ℕ) : ℝ := min (boxWeight k N) (penalty k N a)

theorem weight_nonneg (k N a : ℕ) : 0 ≤ weight k N a :=
  le_min (boxWeight_nonneg _ _) (exp_pos _).le

theorem penalty_zero (k N : ℕ) : 1 ≤ penalty k N 0 := by
  rw [penalty,one_le_exp_iff]
  simp only [Nat.cast_zero,sub_zero]
  exact mul_nonneg (log_nonneg (by norm_num)) (by positivity)

theorem penalty_ge {k : ℕ} (hk : 1 ≤ k) (N a : ℕ) :
    ((2:ℝ)^N)^2 * (2:ℝ)^(-(a:ℤ)) ≤ penalty k N a := by
  have hm : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [← exp_log (by positivity : 0 < ((2:ℝ)^N)^2 * (2:ℝ)^(-(a:ℤ))),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_zpow,penalty,exp_le_exp]
  push_cast
  have hn := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg (α:=ℝ) N)
  have h2 := mul_le_mul_of_nonneg_left hn (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  linarith only [h2]

variable {ρ : Type*} [Fintype ρ] {m : ℕ}
variable {T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ} {E : ρ → ℝ}
    {a : ρ → Vec (m+1)} {U ε : Vec (m+1)} {A Z : Finset (Fin (m+1))}

def boxNorm (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ) (E : ρ → ℝ)
    (a : ρ → Vec (m+1)) (ε U θ : Vec (m+1)) (A Z : Finset (Fin (m+1)))
    (c : Code (Fin (m+1))) : ℝ :=
  ‖∫ y in rect ε U A Z c, residual (multiplier T E a) A Z θ y‖

theorem trivial_bound (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ)
    (E : ρ → ℝ) (a : ρ → Vec (m+1)) (θ : Vec (m+1)) {c : Code (Fin (m+1))}
    (hc : c ∈ codes ε U A Z) :
    boxNorm T E a ε U θ A Z c ≤ common (m+1) := by
  have h := signed_integral_bound (radius_pos c) (signed ε U A Z hc)
    A Z θ (B:=2^Fintype.card (Fin (m+1))) (by positivity)
    (fun y _ => processed_norm (multiplier_norm T E a) A Z y)
  rw [Fintype.card_fin] at h
  exact h.trans (le_trans (by linarith [show (0:ℝ) ≤ 2^(m+1) by positivity])
    (common_ge (Nat.succ_pos m)))

theorem high_bound (H : Normal T E a U) (hε : ∀ i, 0 < ε i) (θ : Vec (m+1))
    {c : Code (Fin (m+1))} (hc : c ∈ codes ε U A Z) :
    boxNorm T E a ε U θ A Z c ≤ common (m+1) * boxWeight (m+1) (high c) := by
  by_cases hn : high c = 0
  · rw [hn,boxWeight_zero,mul_one]
    exact trivial_bound T E a θ hc
  · obtain ⟨j,hj⟩ := high_witness (Nat.pos_of_ne_zero hn)
    obtain ⟨hj',hu⟩ := high_active ε U A Z hε hc (show 0 < c.2 j by omega)
    have he : radius c j = (2:ℝ)^high c := by rw [radius,hj,zpow_natCast]
    exact (H.dyadic_box (radius_pos c) (signed ε U A Z hc) A Z θ hj' hu he).trans
      (mul_le_mul_of_nonneg_right (common_ge (Nat.succ_pos m)) (boxWeight_nonneg _ _))

theorem depth_bound (H : Normal T E a U) (θ : Vec (m+1))
    {c : Code (Fin (m+1))} (hc : c ∈ codes ε U A Z) :
    boxNorm T E a ε U θ A Z c ≤ common (m+1) * penalty (m+1) (high c) (depth c) := by
  by_cases hn : depth c = 0
  · rw [hn]
    exact (trivial_bound T E a θ hc).trans
      (le_mul_of_one_le_right (common_nonneg _) (penalty_zero _ _))
  · obtain ⟨j,hj⟩ := depth_witness (Nat.pos_of_ne_zero hn)
    have hj' := low_active ε U A Z hc (show c.2 j < 0 by omega)
    have he : radius c j = (2:ℝ)^(-(depth c:ℤ)) := by rw [radius,hj]
    have hb := H.small_box (radius_pos c) (signed ε U A Z hc) A Z θ hj'
      (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) (radius_le c)
    rw [Fintype.card_fin,he] at hb
    apply hb.trans
    apply le_trans _ (mul_le_mul_of_nonneg_left
      (penalty_ge (Nat.succ_pos m) (high c) (depth c)) (common_nonneg _))
    unfold common
    exact le_of_eq (by ring)

theorem rectangle_bound (H : Normal T E a U) (hε : ∀ i, 0 < ε i) (θ : Vec (m+1))
    {c : Code (Fin (m+1))} (hc : c ∈ codes ε U A Z) :
    boxNorm T E a ε U θ A Z c ≤ common (m+1) * weight (m+1) (high c) (depth c) := by
  unfold weight
  rcases min_choice (boxWeight (m+1) (high c)) (penalty (m+1) (high c) (depth c)) with he|he
  · rw [he]
    exact high_bound H hε θ hc
  · rw [he]
    exact depth_bound H θ hc

#print axioms penalty_ge
#print axioms rectangle_bound
end Flandrin.FixedCount.Difference.Dyadic

