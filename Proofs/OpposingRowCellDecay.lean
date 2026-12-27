module
public import OpposingRowCellSum

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Real
open scoped InnerProductSpace Topology SchwartzMap ContDiff

theorem row_decay_pointwise {ν r q μ A : ℝ} {n : ℕ}
    (hr : r ≤ 1) (hq : 1 ≤ q) (hA : 1 ≤ A) (hμ : μ = A*q^2) (hn : 0 < n) :
    rowModeDecay ν r q μ n ≤ 2*(Real.sqrt A)⁻¹ +
      if ν*μ ≤ n ∧ r*(n:ℝ) ≤ μ then 1 else 0 := by
  have hAp := zero_lt_one.trans_le hA
  have hq' := zero_lt_one.trans_le hq
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hμ' : A ≤ μ := by rw [hμ]; exact le_mul_of_one_le_right hAp.le (one_le_pow₀ hq)
  have hμp := hAp.trans_le hμ'
  have hsmall := inv_anti₀ (Real.sqrt_pos.mpr hAp) (Real.sqrt_le_sqrt hμ')
  have hlarge : (q^2/μ)^2 ≤ (Real.sqrt A)⁻¹ := by
    rw [show q^2/μ = A⁻¹ by rw [hμ]; field_simp,inv_pow]
    apply inv_anti₀ (Real.sqrt_pos.mpr hAp)
    have hsq : A ≤ A^2 := by nlinarith
    exact (Real.sqrt_le_iff.mpr ⟨hAp.le,hsq⟩).trans hsq
  have hp := (Real.sqrt_pos.mpr hAp).le
  have hinv := inv_nonneg.mpr hp
  split_ifs with h
  · unfold rowModeDecay
    split
    · linarith only [hsmall,hlarge]
    · split <;> linarith only [hinv,hlarge]
  · unfold rowModeDecay
    split
    · linarith only [hsmall,hlarge]
    next hs =>
      split
      · linarith only [hinv,hlarge]
      next hl =>
        apply False.elim
        apply h
        refine ⟨((lt_div_iff₀ hμp).mp (not_le.mp hs)).le,le_of_not_gt ?_⟩
        intro hu
        exact hl ⟨hu.le.trans (mul_le_of_le_one_left hn'.le hr),
          (div_le_iff₀ hn').mpr hu.le⟩

theorem row_decay_sum {ν r : ℝ} (hν : 0 < ν) (hr : 0 < r) (hr' : r ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q R : ℝ}, 1 ≤ q → ∀ (n : ℕ) (s : Finset ℕ),
      (∀ k ∈ s, (2:ℝ)^k ≤ R) →
      (∑ k ∈ s, rowModeDecay ν r q (R*q^2*unequalEta k) (n+1)) ≤ C := by
  obtain ⟨w,hw⟩ := pow_unbounded_of_one_lt (1/(ν*r)) (by norm_num : (1:ℝ)<2)
  have hc : 0 ≤ (1-(Real.sqrt 2)⁻¹)⁻¹ := by
    simpa only [Finset.sum_empty] using radial_half_power_sum ∅
  refine ⟨2*(1-(Real.sqrt 2)⁻¹)⁻¹ + (w:ℝ), by positivity, ?_⟩
  intro q R hq n s hs
  have hp (k) (hk : k ∈ s) : 1 ≤ R*unequalEta k := by
    rw [unequalEta, ← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),one_mul]
    exact hs k hk
  refine (Finset.sum_le_sum (fun k hk => row_decay_pointwise hr' hq (hp k hk)
    (show R*q^2*unequalEta k = R*unequalEta k*q^2 by ring) (Nat.succ_pos n))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_filter]
  exact add_le_add (mul_le_mul_of_nonneg_left (row_half_detuning s hs) (by norm_num))
    (row_transition_count (S:=R*q^2) (x:=((n+1:ℕ):ℝ)) hν hr (by positivity) hw _
      fun _ hk => (Finset.mem_filter.mp hk).2)

#print axioms row_decay_pointwise
#print axioms row_decay_sum
end Wigner.Opposing.Tube
