module
public import OpposingLowTimeNormalization

@[expose] public section

/-! Physical signed-detuning selection evaluated at the inverse time.
For nonpositive radicand the actual positive-quadrant mask vanishes. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.InverseCutoff
open Flandrin.OpposingCutoff.Small (lowWeight)
open scoped Interval ComplexConjugate
variable {U V : ℝ} {p : Params}

def selectedWeight (e : ℝ) (ψE : ℝ → ℝ) (H : VAmplitude) (p : Params)
    (U V : ℝ) (x : ℝ × ℝ) : ℂ :=
  H ((V/inputScale p,x.1/p.q,U/p.R),gamma (shearB e) x.1 x.2/p.eta) *
    (ψE (U/p.R+p.rho^2*(V/inputScale p)):ℂ)

theorem low_time_selection (hq : 0 < p.q) (hη : 0 < p.eta) (e a c L c₀ : ℝ)
    (ψ ψE : ℝ → ℝ) (H : VAmplitude) (U V : ℝ) {z : ℝ} (hz : 0 < z) (g : ℝ) :
    let t := (withG p g).time (shearB e) z
    actualShell e p.R a c L c₀ ψ p.q (p.q*z,t) *
      selectedWeight e ψE H p U V (p.q*z,t) =
      actualAmplitude e a c L c₀ ψ ψE H p ((V/inputScale p,z,U/p.R),g) := by
  intro t
  change _ = H ((V/inputScale p,z,U/p.R),g) *
    actualShell e p.R a c L c₀ ψ p.q (p.q*z,t) * (ψE (U/p.R+p.rho^2*(V/inputScale p)):ℂ)
  by_cases hr : 0 < detuningRad (shearB e) (p.q*z) p.eta g
  · have ht := (signed_detuning_inverse (show 0 < shearB e from paperB_pos e)
      (mul_pos hq hz).ne' hη.ne' hr).2
    rw [← low_chart_time] at ht
    simp only [selectedWeight,mul_div_cancel_left₀ _ hq.ne',t,ht]
    ring
  have ht : t = 0 := by
    rw [show t = _ from low_chart_time e p z g]
    change 2 * Real.sqrt (detuningRad _ _ _ _) = 0
    rw [Real.sqrt_eq_zero_of_nonpos (not_lt.mp hr),mul_zero]
  simp [actualShell,ht]

theorem low_selected_density (hR : 0 < p.R) (hq : 0 < p.q) (hη : 0 < p.eta)
    (hU : 0 < U) (hV : 0 < V) (e a c L c₀ : ℝ) (j ℓ : ℕ)
    (χ ψ ψE : ℝ → ℝ) (H : VAmplitude) {z : ℝ} (hz : 0 < z) (g : ℝ) :
    let t := angularT (shearB e) (p.q*z) (p.eta*g)
    let m := actualShell e p.R a c L c₀ ψ p.q
    (p.q*(4*shearB e*(p.q*z)/t*p.eta)) • (lowDensity e p.R j χ m ℓ (p.q*z,t) U V *
      selectedWeight e ψE H p U V (p.q*z,t)) =
     sphericalConstant * (actualAmplitude e a c L c₀ ψ ψE H p ((V/inputScale p,z,U/p.R),g) *
       (withG p g).tube e (Complex.ofRealCLM ∘ χ) z * (withG p g).scalar e j z *
       angularPart (shearB e) (frequency (1/p.R) (p.q*z)) (ℓ+1) t U V) := by
  dsimp only
  rw [← low_chart_time,← smul_mul_assoc,low_time_density hR hq hU hV e j ℓ χ _ hz g,
    ← low_time_selection hq hη e a c L c₀ ψ ψE H U V hz g]
  ring

end Flandrin.OpposingTemporal.Stationary.Low
