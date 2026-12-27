module
public import OpposingLowWhole

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

attribute [local instance] Measure.Subtype.measureSpace
attribute [local instance] interval_volume
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

variable {J : ι → VAmplitude} {f : ι → Params}

variable {ζ : ℝ → ℂ} {E : Plane → ℂ} {c₀ : ℝ}

def inputScale (s : Params) := s.R*s.q^2*s.rho^2

/-- Kernel in the original energy variables u and v, before unitary
dilation. The integrations are still in the dyadic variables z and g. -/
def radialBand (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (n : ℕ)
    (s : Params) (u v : ℝ) :=
  sphericalConstant * ∫ z in (1/2:ℝ)..2, ∫ g in (-2:ℝ)..2,
    H ((v/inputScale s,z,u/s.R),g) * (withG s g).tube e χ z * (withG s g).scalar e j z *
      angularPart (shearB e) (frequency (1/s.R) (s.q*z)) n
        ((withG s g).time (shearB e) z) u v

theorem scale_identity (hr : 0 < s.R) (hq : 0 < s.q) (hp : 0 < s.rho) :
    √s.R*√(inputScale s) = s.lambda*s.rho := by
  rw [← Real.sqrt_mul hr.le,show s.R*inputScale s = (s.lambda*s.rho)^2 by
    unfold inputScale Params.lambda;ring,Real.sqrt_sq (by unfold Params.lambda; positivity)]

theorem radial_chart (hr : 0 < s.R) (hq : 0 < s.q) (hp : 0 < s.rho)
    (e : ℝ) (j n : ℕ) (χ : ℝ → ℂ) (H : VAmplitude) (U W : ℝ) :
    radialKernel e j χ H n s U W =
      (√s.R:ℂ)*(√(inputScale s):ℂ)*radialBand e j χ H n s (s.R*U) (inputScale s*W) := by
  have hi : 0 < inputScale s := by unfold inputScale; positivity
  have hx := mul_div_cancel_left₀ U hr.ne'
  have hy := mul_div_cancel_left₀ W hi.ne'
  have hu : outEnergy s U = s.R*U := rfl
  have hv : inEnergy s W = inputScale s*W := by unfold inputScale inEnergy; ring
  rw [← Complex.ofReal_mul,scale_identity hr hq hp,radialKernel,radialBand,mul_left_comm]
  simp only [hx,hy,radialAt,hu,hv]

theorem radial_zero_input (hh : ChartMask a b c d H) (e c₀ L : ℝ)
    (j n : ℕ) (χ ζ : ℝ → ℂ) (E : Plane → ℂ) (R q η ρ U W : ℝ)
    (hw : W ∉ Icc a b) :
    radialRetained e c₀ L j χ ζ E H R q η ρ n U W = 0 := by
  have hz (z g : ℝ) : H ((W,z,U),g) = 0 := hh.outside (fun hx => hw hx.1) g
  change sphericalConstant * ((↑(_ : ℝ):ℂ) * ∫ z in (1/2:ℝ)..2,
    ∫ g in (-2:ℝ)..2, H ((W,z,U),g) * _ * _ * _ * _) = 0
  simp only [hz,zero_mul,mul_zero,intervalIntegral.integral_zero]

def physicalBand (e c₀ L : ℝ) (j : ℕ) (χ ζ : ℝ → ℂ) (E : Plane → ℂ)
    (H : VAmplitude) (R q η ρ : ℝ) (n : ℕ) :=
  let s : Params := ⟨R,q,η,1,ρ,0⟩
  radialBand e j χ (remainingMask (shearB e) c₀ L ζ E H s) n s

end Flandrin.OpposingTemporal.Stationary.Low
