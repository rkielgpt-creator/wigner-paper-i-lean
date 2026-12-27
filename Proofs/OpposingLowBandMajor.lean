module
public import OpposingLowBandStrip

@[expose] public section

/-! A single signed band occupies a translated time strip of width
proportional to qη. This estimate also applies when η exceeds q. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (LowMask lowWeight lowWeight_bound)
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff

variable {a b c d r e B C d₀ a₁ c₁ L c₀ : ℝ} {H : VAmplitude}
variable {j ℓ : ℕ} {χ ψE ψ : ℝ → ℝ} {m : ℝ × ℝ → ℂ} {p : Params}

theorem selected_band_major
    (hh : ChartMask a b c d H) (hr : 0 < p.R) (hq : 0 < p.q)
    (hρ : 0 < p.rho) (hη : 0 < p.eta) (hm : LowMask (paperB e) p.q d₀ m)
    (hB : 0 ≤ B) (hb : ∀ x, ‖lowWeight e p.R j χ m x‖ ≤ B) (hC : 0 ≤ C)
    (hc : ∀ U V x, ‖selectedWeight e ψE H p U V x‖ ≤ C)
    (ℓ : ℕ) (v f : Data ℝ) {x : ResidualPoint}
    (hx : x.1 ∈ Function.support m) (ht : 0 < x.1.2) (hU : 0 < x.2.1) (hV : 0 < x.2.2) :
    ‖selectedJoint e j χ m ℓ ψE H p v f x‖ ≤
      stripMajor e p.q (inputScale p*b) (bandWidth e p) v f (B*(p.q^2)⁻¹*Real.pi^2*C)
        (d*p.R) x := by
  have hf := tinyMajor_nonneg (inputScale p*b) f x.2.2
  have hv := tinyMajor_nonneg (d*p.R) v x.2.1
  by_cases hz : selectedWeight e ψE H p x.2.1 x.2.2 x.1 = 0
  · simp only [selectedJoint,hz,mul_zero,zero_mul,norm_zero,stripMajor]
    exact mul_nonneg (indicator_nonneg (fun _ _ => by positivity) _) (mul_nonneg hv hf)
  obtain ⟨ht',hu,ha⟩ := selected_band_support hh hr hq hρ hη ht hz
  rw [stripMajor,indicator_of_mem ht']
  have h₁ := tinyMajor_le v ⟨hU.le,hu⟩
  have h₂ := tinyMajor_le f ⟨hV.le,ha.2⟩
  have h₃ := tinyPrefactor (shearB_one_le e) p.R hq (hm.band x.1 hx).1
  have h₄ := retained_radial_contraction (zero_lt_one.trans_le (shearB_one_le e))
    (one_div_pos.mpr hr).le x.1.1 x.1.2 hU.le hV.le ℓ
  have h₅ := mul_le_mul (mul_le_mul (hb x.1) h₃ (norm_nonneg _) hB) h₄ (norm_nonneg _)
    (by positivity)
  simp only [selectedJoint,lowDensity,norm_mul,RCLike.norm_conj]
  calc
    _ ≤ B*(p.q^2)⁻¹ * (Real.pi^2*√x.2.1*√x.2.2) *
        (C*(‖v x.2.1‖*‖f x.2.2‖)) := by
      exact mul_le_mul h₅ (mul_le_mul_of_nonneg_right (hc _ _ _) (by positivity))
        (by positivity) (by positivity)
    _ = B*(p.q^2)⁻¹*Real.pi^2*C * ((√x.2.1*‖v x.2.1‖)*(√x.2.2*‖f x.2.2‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (by positivity) hv) (by positivity)

end Flandrin.OpposingTemporal.Stationary.Low
