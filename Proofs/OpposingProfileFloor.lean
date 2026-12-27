module
public import OpposingProfileMask

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff
open Real
open Flandrin.OpposingCutoff.Small (EnergyMask annularMask diskMask LowMask lowWeight)

variable {e M q a₁ c₁ L c₀ : ℝ} {ψ : ℝ → ℝ}

/-- On the true support of a relative low shell, the central deletion
bounds the signed detuning away from zero. -/
theorem profile_detuning_floor (hM : 0 < M) (hq : 0 < q) (hq' : 2*q ≤ 1)
    (hL : 16*shearB e ≤ L) (hc : 0 < c₀) (hc' : c₀ ≤ 1) {p : ℝ × ℝ}
    (hp : actualShell e M a₁ c₁ L c₀ ψ q p ≠ 0) :
    2*M⁻¹ < |gamma (shearB e) p.1 p.2| := by
  obtain ⟨hz,ht,_⟩ := actualShell_support hq hq' hc hc' hp
  have hτ := (div_pos_iff_of_pos_right hq).mp ((by norm_num : (0:ℝ) < 1/2).trans_le hz.1)
  have hτ' := ((div_le_iff₀ hq).mp hz.2).trans hq'
  have hb := shearB_one_le e
  have hb' := zero_lt_one.trans_le hb
  have hL' : 0 < L := by linarith
  have hn : 1 < |tubeCoordinate e p/(L*(1/M))| := by
    by_contra! hx
    apply hp
    simp only [actualShell,ite_eq_left (And.intro hτ ht),actualFactors,actualBump_plateau.one _ hx,
      sub_self,zero_mul,mul_zero,Complex.ofReal_zero]
  rw [abs_div,abs_of_pos (by positivity : 0 < L*(1/M)),lt_div_iff₀ (by positivity),
    one_mul,one_div,tubeCoordinate,abs_of_pos ht] at hn
  have hv : 1 ≤ p.2 + center (shearB e) p.1 := by linarith [(center_bounds hb hτ.le).1]
  have hh := congrArg abs (angular_detuning_exact (t:=p.2) hb' hτ)
  rw [abs_mul,abs_of_pos (zero_lt_one.trans_le hv),abs_mul,
    abs_of_pos (by positivity : 0 < 8*shearB e*p.1)] at hh
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ 8*shearB e)
  calc
    8*shearB e*(2*M⁻¹) = 16*shearB e*M⁻¹ := by ring
    _ ≤ L*M⁻¹ := mul_le_mul_of_nonneg_right hL (by positivity)
    _ < _ := hn
    _ ≤ _ := le_mul_of_one_le_right (abs_nonneg _) hv
    _ = _ := hh
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hτ') (abs_nonneg _)

#print axioms profile_detuning_floor
end Flandrin.OpposingTemporal.Stationary.Low
