module
public import OpposingWideRow
public import Mathlib.Analysis.SpecificLimits.Normed

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open Set Flandrin.OpposingShell

theorem wide_cost_sum {B D c : ℝ} (w m : ℕ) (hB : 0 ≤ B) (hD : 0 ≤ D) (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ J : Finset ℤ, (∀ k ∈ J, c/8 ≤ dyadic k) →
      ∑ k ∈ J, wideRowCost B D w m k ≤ C := by
  obtain ⟨d,hd⟩ := exists_mem_Ico_zpow (lt_min one_pos (by positivity : 0 < c/8))
    (by norm_num : (1:ℝ)<2)
  have hd' : d ≤ 0 := by
    apply (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
    rw [zpow_zero]
    exact hd.1.trans (min_le_left _ _)
  have hp := dyadic_pos d
  let A := ((w:ℝ)+4+2*m)*B + 4*D
  let F := ((m:ℝ)+2)*B
  have hA : 0 ≤ A := by unfold A; positivity
  have hF : 0 ≤ F := by unfold F; positivity
  let f (i : ℕ) := (A * (1/2:ℝ)^i + F * ((i:ℝ)*(1/2:ℝ)^i))/dyadic d
  have hf (i : ℕ) : 0 ≤ f i := by unfold f; positivity
  have h₁ : Summable (fun i : ℕ => (i:ℝ)*(1/2:ℝ)^i) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (by norm_num : ‖(1/2:ℝ)‖ < 1)
  have hs : Summable f := ((summable_geometric_two.mul_left A).add (h₁.mul_left F)).div_const _
  refine ⟨∑' i, f i,tsum_nonneg hf,?_⟩
  intro J hJ
  have hlo (k) (hk : k ∈ J) : d ≤ k :=
    (zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
      (hd.1.trans ((min_le_right _ _).trans (hJ k hk)))
  let n := fun k : ℤ => (k-d).toNat
  have hn : InjOn n (J : Set ℤ) := by
    intro i hi j hj h
    have hi' := hlo i hi
    have hj' := hlo j hj
    unfold n at h
    omega
  have he (k) (hk : k ∈ J) : wideRowCost B D w m k ≤ f (n k) := by
    have hdk := hlo k hk
    have hu : k.toNat ≤ n k := by unfold n; omega
    have hv : dyadic k = dyadic d * 2^(n k) := by
      rw [dyadic,dyadic,← zpow_natCast,← zpow_add₀ (by norm_num)]
      congr 1
      unfold n
      omega
    calc
      _ = (A + k.toNat*F) / dyadic k := by unfold wideRowCost A F; ring
      _ ≤ (A + n k*F) / dyadic k :=
        div_le_div_of_nonneg_right (add_le_add_right
          (mul_le_mul_of_nonneg_right (by exact_mod_cast hu) hF) _) (dyadic_pos k).le
      _ = _ := by
        unfold f
        rw [hv,div_pow,one_pow]
        field_simp
  refine (Finset.sum_le_sum he).trans ?_
  simpa only [Finset.sum_image hn] using hs.sum_le_tsum (J.image n) (fun i _ => hf i)

#print axioms wide_cost_sum
end Wigner.Opposing.Tube
