module
public import FixedCountLarge
public import FixedDyadic

@[expose] public section

/-! # Putting the decay in summable dyadic form -/
noncomputable section
namespace Flandrin.FixedCount.Difference
open MeasureTheory Set Oscillator Oscillation
open Wigner.FixedCount (BoxBound)

def decayC : ℝ := 2 * threshold ^ 5
def decayc : ℝ := 1/4
def boxWeight (k N : ℕ) : ℝ :=
  if threshold*k < height ((2:ℝ)^N) ∧ N ≠ 0 then
    Real.exp (-height ((2:ℝ)^N)/2) else 1

theorem decayc_pos : 0 < decayc := by unfold decayc;norm_num

theorem boxWeight_nonneg (k N : ℕ) : 0 ≤ boxWeight k N := by
  unfold boxWeight
  split <;> positivity

theorem boxWeight_zero (k : ℕ) : boxWeight k 0 = 1 := by simp [boxWeight]

theorem dyadic_height (N : ℕ) : (N:ℝ)+1 ≤ 2*height ((2:ℝ)^N)^5 := by
  have hl := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)
  have he := height_eq (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := N))
  rw [Real.log_pow] at he
  nlinarith only [he,mul_le_mul_of_nonneg_left hl (show (0:ℝ) ≤ N by positivity)]

theorem boxWeight_bound (k N : ℕ) (hk : 1 ≤ k) :
    BoxBound k decayC decayc ((N:ℝ)+1) (boxWeight k N) := by
  have hv := dyadic_height N
  have hp : 0 ≤ height ((2:ℝ)^N) := by
    have := Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := N))
    unfold height
    positivity
  unfold boxWeight
  split
  · right
    let t := height (Real.exp N)
    have ht : 0 ≤ t := by unfold t height;rw [Real.log_exp];positivity
    have he : t^5 = (N:ℝ)+1 := by
      have hh := height_eq (Real.one_le_exp (x := N) (by positivity))
      rw [Real.log_exp] at hh
      unfold t
      linarith only [hh]
    have h : t ≤ 2*height ((2:ℝ)^N) := by
      apply (pow_le_pow_iff_left₀ ht (by positivity) (by decide : 5 ≠ (0:ℕ))).mp
      rw [he,mul_pow]
      linarith only [hv,show 0 ≤ height ((2:ℝ)^N)^5 by positivity]
    exact ⟨t,ht,he,Real.exp_le_exp.mpr (by unfold decayc;linarith only [h])⟩
  · rename_i hn
    left
    refine ⟨?_,le_rfl⟩
    by_cases hz : N = 0
    · subst N
      simp only [Nat.cast_zero,zero_add,decayC]
      exact one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ threshold_ge))
        (one_le_pow₀ (by exact_mod_cast hk))
    have he : height ((2:ℝ)^N) ≤ threshold*k := le_of_not_gt (fun h => hn ⟨h,hz⟩)
    refine hv.trans ?_
    rw [decayC,mul_assoc,←mul_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp he 5) zero_le_two

variable {ρ : Type*} [Fintype ρ] {m : ℕ}
variable {T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ} {E : ρ → ℝ}
  {a : ρ → Vec (m+1)} {U s l u : Vec (m+1)}

theorem Normal.dyadic_box (H : Normal T E a U) (hs : ∀ i, 0 < s i) (h : SignedBox s l u)
    (A Z : Finset (Fin (m+1))) (θ : Vec (m+1)) {j : Fin (m+1)} (hj : j ∉ A ∪ Z)
    (hu : 1 < U j) {N : ℕ} (he : s j = (2:ℝ)^N) :
    ‖∫ y in Icc l u, residual (multiplier T E a) A Z θ y‖ ≤
      (3 * 2^(m+1)) * boxWeight (m+1) N := by
  unfold boxWeight
  split
  · rename_i hn
    have hv : 1 ≤ s j := by rw [he];exact one_le_pow₀ (by norm_num)
    have hh : threshold*((m:ℝ)+1) ≤ height (s j) := by
      rw [he,← Nat.cast_one (R := ℝ),← Nat.cast_add]
      exact hn.1.le
    apply (H.large_box hs h A Z θ hj hu hv hh).trans_eq
    rw [he]
    ring
  · apply (signed_integral_bound hs h A Z θ (by positivity : (0:ℝ) ≤ 2^Fintype.card (Fin (m+1)))
      (fun y _ => processed_norm (multiplier_norm T E a) A Z y)).trans
    rw [Fintype.card_fin,mul_one]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)

#print axioms boxWeight_bound
#print axioms Normal.dyadic_box
end Flandrin.FixedCount.Difference
