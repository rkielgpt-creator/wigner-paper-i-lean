module
public import OpposingProfileFloor

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

theorem profile_signed_grid {M c₀ δ : ℝ} (hM : 0 < M)
    (hc : 0 < c₀) (hcδ : 12*c₀ ≤ δ) :
    ∃ E : Finset ℤ, (∀ k ∈ E, 1 ≤ M*dyadic k ∧ 2*dyadic k ≤ δ) ∧
      ∀ γ : ℝ, 2*M⁻¹ < |γ| → |γ| ≤ 3*c₀ →
        ∑ k ∈ E, actualZ (γ/dyadic k) = 1 := by
  obtain ⟨l,hl⟩ := exists_mem_Ico_zpow (inv_pos.mpr hM) (by norm_num : (1:ℝ)<2)
  obtain ⟨u,hu⟩ := exists_mem_Ico_zpow (by positivity : 0 < 3*c₀) (by norm_num : (1:ℝ)<2)
  refine ⟨actualGrid l u,?_,?_⟩
  · intro k hk
    have h := actualGrid_bounds hl.2 hu.1 hk hM
    exact ⟨h.1,by linarith [h.2]⟩
  intro γ hlo hhi
  have he : actualBump (γ/dyadic l) = 0 := by
    apply actualBump_plateau.zero
    rw [abs_div,abs_of_pos (dyadic_pos _),lt_div_iff₀ (dyadic_pos _)]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl.1 (by norm_num)) hlo
  have hu' : |γ| ≤ dyadic (l+((u+1-l).toNat:ℤ)) :=
    (hhi.trans hu.2.le).trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  rw [actualGrid_sum,he,sub_zero]
  apply actualBump_plateau.one
  rw [abs_div,abs_of_pos (dyadic_pos _),div_le_one (dyadic_pos _)]
  exact hu'

#print axioms profile_signed_grid
end Flandrin.OpposingTemporal.Stationary.Low
