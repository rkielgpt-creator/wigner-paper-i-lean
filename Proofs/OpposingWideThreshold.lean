module
public import OpposingWideError

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingShell

def wideThreshold (k : ℤ) (m : ℕ) := 2 + (2+k.toNat)*m + k.toNat

theorem wide_scale_upper (k : ℤ) : dyadic k ≤ 2^k.toNat := by
  rw [dyadic,← zpow_natCast]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem wide_threshold_bounds (k : ℤ) (m : ℕ) :
    4 ≤ (2:ℝ)^wideThreshold k m ∧ (2+dyadic k)^m * dyadic k ≤ (2:ℝ)^wideThreshold k m := by
  have hk := wide_scale_upper k
  have h1 : (1:ℝ) ≤ 2^k.toNat := one_le_pow₀ (by norm_num)
  have h2 : 2 + dyadic k ≤ 2^(2+k.toNat) := by rw [pow_add]; linarith
  constructor
  · exact le_trans (by norm_num : (4:ℝ) ≤ 2^2)
      (pow_le_pow_right₀ (by norm_num) (by unfold wideThreshold; omega))
  have hp := dyadic_pos k
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h2 m) hk hp.le (by positivity)).trans ?_
  rw [← pow_mul,← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by unfold wideThreshold; omega)

theorem wide_short_count {R : ℝ} {N : ℕ} {I : Finset ℤ}
    (hR : 0 < R) (hlo : ∀ i ∈ I, 1/2 ≤ R*dyadic i)
    (hhi : ∀ i ∈ I, R*dyadic i < 2^N) : I.card ≤ N+1 := by
  rcases I.eq_empty_or_nonempty with rfl|hn
  · simp
  let o := I.min' hn
  have ho := hlo o (I.min'_mem hn)
  have hs : I ⊆ Finset.Icc o (o+N) := by
    intro i hi
    refine Finset.mem_Icc.mpr ⟨I.min'_le _ hi,?_⟩
    by_contra! h
    have he : dyadic o * (2:ℝ)^(N+1) ≤ dyadic i := by
      rw [dyadic,dyadic,← zpow_natCast,← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have he' := mul_le_mul_of_nonneg_left he hR.le
    rw [← mul_assoc,pow_succ] at he'
    linarith only [he',hhi i hi,mul_le_mul_of_nonneg_right ho
      (by positivity : 0 ≤ (2:ℝ)^N)]
  refine (Finset.card_le_card hs).trans ?_
  rw [Int.card_Icc]
  omega

#print axioms wide_scale_upper
#print axioms wide_threshold_bounds
#print axioms wide_short_count
end Wigner.Opposing.Tube
