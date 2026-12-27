module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube

/-- If a detuning lies inside the shrunken chart and violates the
equal-energy product cap, both unequal estimates apply at this scale. -/
theorem residual_bad_scale {q η r H : ℝ} (hq : 0 < q) (hh : 0 < H)
    (hm : η ≤ H/2) (hr : η ≤ r*H/2) (hb : H < q*η) :
    2 < q ∧ 1/q ≤ r := by
  have ha : 2*H < q*H := by linarith only [hb,mul_le_mul_of_nonneg_left hm hq.le]
  have hc : 1*H ≤ (r*q)*H := by
    linarith only [hh,hb,mul_le_mul_of_nonneg_left hr hq.le]
  exact ⟨lt_of_mul_lt_mul_right ha hh.le, (div_le_iff₀ hq).mpr (le_of_mul_le_mul_right hc hh)⟩

/-- Any finite collection of active detuning indices costs at most
one factor of the level R. This includes sparse selections. -/
theorem residual_count {R : ℝ} (hR : 1 ≤ R) (s : Finset ℕ)
    (hs : ∀ k ∈ s, (2:ℝ)^k ≤ R) : (s.card:ℝ) ≤ R := by
  by_cases he : s.Nonempty
  · let k := s.max' he
    have hm : s ⊆ Finset.range (k+1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' s i hi))
    have hc := Finset.card_le_card hm
    rw [Finset.card_range] at hc
    have hk : k+1 ≤ 2^k := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
    exact (show (s.card:ℝ) ≤ (2:ℝ)^k by exact_mod_cast hc.trans hk).trans (hs k (s.max'_mem he))
  · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty,Nat.cast_zero]
    exact zero_le_one.trans hR

theorem residual_exterior_sum {R C : ℝ} (hR : 1 ≤ R) (hc : 0 ≤ C)
    (t : Finset ℕ) (s : ℕ → Finset ℕ)
    (hs : ∀ m ∈ t, ∀ k ∈ s m, (2:ℝ)^k ≤ R) :
    (∑ m ∈ t, ∑ _k ∈ s m, C / (R * (2:ℝ)^m)) ≤ 2*C := by
  have hr := zero_lt_one.trans_le hR
  have hg : (∑ m ∈ t, (1/2:ℝ)^m) ≤ 2 :=
    (summable_geometric_two.sum_le_tsum t (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  calc
    _ ≤ ∑ m ∈ t, (1/2:ℝ)^m * C := by
      refine Finset.sum_le_sum ?_
      intro m hm
      rw [Finset.sum_const,nsmul_eq_mul]
      refine (mul_le_mul_of_nonneg_right (residual_count hR (s m) (hs m hm)) (by positivity)).trans_eq ?_
      rw [div_pow,one_pow]
      field_simp
    _ = (∑ m ∈ t, (1/2:ℝ)^m)*C := by rw [Finset.sum_mul]
    _ ≤ 2*C := mul_le_mul_of_nonneg_right hg hc

#print axioms residual_bad_scale
#print axioms residual_count
#print axioms residual_exterior_sum
end Wigner.Opposing.Tube
