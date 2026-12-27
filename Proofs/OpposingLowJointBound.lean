module
public import OpposingLowJointDensity

@[expose] public section

/-! Absolute integrability before changing the order of integration.
Neither radial datum requires continuity or compact support. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell (Data)
open Flandrin.OpposingCutoff.Small (LowMask lowWeight lowWeight_bound)
open scoped Real ComplexConjugate
variable {M q T e d B : ℝ} {j : ℕ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

theorem lowJoint_le (hM : 0 < M) (hq : 0 < q) (hT : 0 < T)
    (hm : LowMask (paperB e) q d m) (hB : 0 ≤ B)
    (hb : ∀ p, ‖lowWeight e M j χ m p‖ ≤ B) (s : ℝ) (ℓ : ℕ) (v f : Data ℝ)
    {p : ℝ × ℝ} (hp : p ∈ Function.support m) {U V : ℝ} (hU : 0 < U) (hV : 0 < V) :
    ‖lowJoint e M q s T j χ m ℓ v f (p,U,V)‖ ≤ B*(q^2)⁻¹*Real.pi^2 *
      (tinyMajor ((2*T)^2*M) v U * tinyMajor ((2*T)^2*(q*√M)^2) f V) := by
  have hv := tinyMajor_nonneg ((2*T)^2*M) v U
  have hf := tinyMajor_nonneg ((2*T)^2*(q*√M)^2) f V
  by_cases hz : lowEnergyMask M q s T (U,V) = 0
  · simp only [lowJoint,hz,zero_mul,mul_zero,norm_zero]
    positivity
  obtain ⟨hx,hy⟩ := lowEnergyMask_inside hM hq hT hz
  have h₁ := tinyMajor_le v ⟨hU.le,hx⟩
  have h₂ := tinyMajor_le f ⟨hV.le,hy⟩
  have h₃ := tinyPrefactor (shearB_one_le e) M hq (hm.band p hp).1
  have h₄ := retained_radial_contraction (zero_lt_one.trans_le (shearB_one_le e)) (one_div_pos.mpr hM).le p.1 p.2
    hU.le hV.le ℓ
  have h₅ : ‖lowEnergyMask M q s T (U,V)‖ ≤ 1 := by
    unfold lowEnergyMask
    exact retainedEnergyMask_bound _ _ _ _ _
  have h₆ := mul_le_mul (mul_le_mul (hb p) h₃ (norm_nonneg _) hB) h₄ (norm_nonneg _)
    (show 0 ≤ B * (q^2)⁻¹ by positivity)
  have h₇ := mul_le_of_le_one_left (mul_nonneg (norm_nonneg (v U)) (norm_nonneg (f V))) h₅
  simp only [lowJoint,lowDensity,norm_mul,RCLike.norm_conj]
  calc
    _ ≤ B*(q^2)⁻¹ * (Real.pi^2*√U*√V) * (‖v U‖*‖f V‖) := by
      exact mul_le_mul h₆ h₇ (mul_nonneg (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))) (by positivity)
    _ = B*(q^2)⁻¹*Real.pi^2 * ((√U*‖v U‖)*(√V*‖f V‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) hv) (by positivity)

end Wigner.Opposing.Tube
