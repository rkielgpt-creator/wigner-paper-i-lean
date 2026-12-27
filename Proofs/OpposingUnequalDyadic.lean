module
public import OpposingUnequalRows
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube

open Set MeasureTheory Wigner.PaperOneTrapasso
open scoped ContDiff SchwartzMap

/-- Dyadic frequency and detuning scales on the retained ranges. -/
def unequalQ (m : ℕ) : ℝ := 2^m
def unequalEta (k : ℕ) : ℝ := 1/2^k

theorem unequalQ_one_le (m : ℕ) : 1 ≤ unequalQ m :=
  one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)

theorem unequalEta_mem (k : ℕ) : 0 < unequalEta k ∧ unequalEta k ≤ 1 := by
  unfold unequalEta
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (unequalQ_one_le k)⟩

private theorem unequal_pow_sum (n : ℕ) :
    (∑ k ∈ Finset.range (n+1), ((2:ℝ)^k)^2) ≤ 2*((2:ℝ)^n)^2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ,pow_succ (2:ℝ) n]
    linarith only [ih,sq_nonneg ((2:ℝ)^n)]

/-- Absolute summation of the inverse-square estimate in detuning.
The last retained index need not be at the transition. -/
theorem unequal_eta_sum {A C : ℝ} (hC : 0 ≤ C) (s : Finset ℕ)
    (h : ∀ k ∈ s, 1 ≤ A*unequalEta k) :
    (∑ k ∈ s, C/(A*unequalEta k)^2) ≤ 2*C := by
  rcases s.eq_empty_or_nonempty with h0|hne
  · rw [h0,Finset.sum_empty]; positivity
  let n := s.max' hne
  have hlast := h n (s.max'_mem hne)
  have hn : (2:ℝ)^n ≤ A := by
    unfold unequalEta at hlast
    rw [←mul_div_assoc,mul_one] at hlast
    simpa using (le_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).mp hlast
  have hA : 0 < A := lt_of_lt_of_le (by positivity) hn
  have hs : s ⊆ Finset.range (n+1) := by
    intro k hk
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (s.le_max' k hk))
  calc
    _ = ∑ k ∈ s, (C / A^2) * ((2:ℝ)^k)^2 := by
      apply Finset.sum_congr rfl
      intro k _
      unfold unequalEta
      field_simp
    _ = (C / A^2) * ∑ k ∈ s, ((2:ℝ)^k)^2 := by rw [Finset.mul_sum]
    _ ≤ (C / A^2) * (2*A^2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (Finset.sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)).trans
        ((unequal_pow_sum n).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) hn 2) (by norm_num)))
    _ = _ := by field_simp

/-- The spectator exponent makes the retained high-frequency bound
absolutely summable after summing the detuning scales at fixed mode. -/
theorem unequal_high_sum {j : ℕ} (hj : j ≤ 2) {C R : ℝ} (hC : 0 ≤ C)
    (t : Finset ℕ) (s : ℕ → Finset ℕ)
    (h : ∀ m ∈ t, ∀ k ∈ s m, 1 ≤ R*(unequalQ m)^2*unequalEta k) :
    (∑ m ∈ t, ∑ k ∈ s m, C*unequalQ m^((j:ℝ)/2-2)/
      (R*(unequalQ m)^2*unequalEta k)^2) ≤ 4*C := by
  have hj' : (j:ℝ) ≤ 2 := by exact_mod_cast hj
  have hgeom : (∑ m ∈ t, (1/2:ℝ)^m) ≤ 2 :=
    (summable_geometric_two.sum_le_tsum t (fun _ _ => by positivity)).trans_eq tsum_geometric_two
  calc
    _ ≤ ∑ m ∈ t, 2*C*(1/2:ℝ)^m := by
      apply Finset.sum_le_sum
      intro m hm
      have hq := unequalQ_one_le m
      have hq0 := zero_lt_one.trans_le hq
      have hpow : unequalQ m^((j:ℝ)/2-2) ≤ (1/2:ℝ)^m := by
        have h1 := Real.rpow_le_rpow_of_exponent_le hq
          (show (j:ℝ)/2-2 ≤ -1 by linarith only [hj'])
        simpa only [Real.rpow_neg_one,unequalQ,one_div,inv_pow] using h1
      refine (unequal_eta_sum (C:=C*unequalQ m^((j:ℝ)/2-2)) (by positivity) (s m)
        (h m hm)).trans ?_
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2*C*(∑ m ∈ t, (1/2:ℝ)^m) := by rw [Finset.mul_sum]
    _ ≤ 2*C*2 := mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = _ := by ring

#print axioms unequalQ_one_le
#print axioms unequalEta_mem
#print axioms unequal_eta_sum
#print axioms unequal_high_sum
end Wigner.Opposing.Tube
