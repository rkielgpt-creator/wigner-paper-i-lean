module
public import OpposingLowActualPullback

@[expose] public section

/-! No error is incurred by the two additional global smooth-window
factors on the retained low bands, including the edges of the cutoff. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Flandrin.OpposingGlobal
open Flandrin.OpposingShell Flandrin.InverseCutoff Local
open scoped Interval
variable {e a c L c₀ δ μ : ℝ} {ψ : ℝ → ℝ}

def actualAmplitude (e a c L c₀ : ℝ) (ψ ψE : ℝ → ℝ) (H : VAmplitude)
    (s : Params) (x : VPoint) :=
  H x * actualShell e s.R a c L c₀ ψ s.q
    (s.q*x.1.2.1,(withG s x.2).time (shearB e) x.1.2.1) *
    (ψE (x.1.2.2+s.rho^2*x.1.1) : ℂ)

theorem actualBand_eq {s : Params} (hb : Band (shearB e) δ μ)
    (hM : 1 ≤ s.R) (hq : 0 < s.q) (hq' : 2*s.q ≤ 1)
    (hd : s.q ≤ δ) (hη : 2*|s.eta| ≤ δ)
    (ha : 2*s.q ≤ a) (hc : 2*s.q*(3*c₀) ≤ c) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (j n : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (ψE : ℝ → ℝ) (u v : ℝ) :
    literalBand e c₀ L j χ actualBump ψ ψE (actualChart H) s n u v =
      radialBand e j χ (actualAmplitude e a c L c₀ ψ ψE H s) n s u v := by
  rw [literalBand,radialBand,radialBand]
  apply congrArg (sphericalConstant * ·)
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (1/2:ℝ) ≤ 2)] at hz
  dsimp only
  apply intervalIntegral.integral_congr
  intro g hg
  rw [uIcc_of_le (by norm_num : (-2:ℝ) ≤ 2)] at hg
  have hz' : z ∈ times := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hg' : |s.eta*g| ≤ δ := by
    rw [abs_mul,mul_comm]
    exact (mul_le_mul_of_nonneg_right (abs_le.mpr hg) (abs_nonneg _)).trans hη
  have hm := hb.domain (show ((withG s g).freq,z) ∈ disk δ ×ˢ times from
    ⟨disk_mem hq.le hd hg',hz'⟩)
  have ht : 0 < (withG s g).time (shearB e) z :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr hm.2.1)
  dsimp only
  rw [actualShell_pullback hM hq hq' ha hc hc₀ hc₁ H ψE
    ((v/inputScale s,z,u/s.R),g) (by exact (by norm_num : (0:ℝ) < 1/2).trans_le hz.1) ht]
  rfl

end Flandrin.OpposingTemporal.Stationary.Low
