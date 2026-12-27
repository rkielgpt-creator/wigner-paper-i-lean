module
public import OpposingLowAnglePhase

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

def harmonicFamily (e : ℝ) (j : ℕ) (χ : ℝ → ℂ) (H : VAmplitude)
    (n : ℕ) (s : Params) (θ : ℝ) :=
  resonantShell e j χ H n (withAngle s θ)

theorem Domain.joint (h : Domain e a b c d r δ μ δ₀ K V) (j n : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (hc : Scene s K) :
    jointly (harmonicFamily e j χ H n s) := by
  let G (x : Physical) (z g : ℝ) :=
    atPhysicalG e j χ H n (withAngle s x.1) (x.2.2,z,x.2.1) g
  have hg : Continuous (fun y : (Physical × ℝ) × ℝ => G y.1.1 y.1.2 y.2) := by
    let f (y : (Physical × ℝ) × ℝ) : ℝ × VPoint :=
      (y.1.1.1,(y.1.1.2.2,y.1.2,y.1.1.2.1),y.2)
    have hf : Continuous f := by unfold f; fun_prop
    have he : (fun y : (Physical × ℝ) × ℝ => G y.1.1 y.1.2 y.2) = fun y =>
        wave (-(n:ℝ)*y.1.1.1) *
        atG e j χ H (withAngle s (f y).1) (f y).2.1 (f y).2.2 := by
      funext y
      exact h.exact_g j n hh (hs.angle _) (hc.angle _) _ _
    rw [he]
    exact (wave_continuous.comp (show Continuous (fun y : (Physical × ℝ) × ℝ =>
      -(n:ℝ)*y.1.1.1) by fun_prop)).mul ((h.joint_g j hχ hh hs hc).comp hf)
  have hz : Continuous (fun y : Physical × ℝ => ∫ g in (-2:ℝ)..2, G y.1 y.2 g) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun y : Physical × ℝ => G y.1 y.2) hg continuous_const
  have ha : Continuous (fun x : Physical =>
      ∫ z in (1/2:ℝ)..2, ∫ g in (-2:ℝ)..2, G x z g) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun x z => ∫ g in (-2:ℝ)..2, G x z g) hz continuous_const
  exact (continuous_const (y:=((s.lambda*s.rho:ℝ):ℂ))).mul ha

theorem ChartMask.zero_family (hh : ChartMask a b c d H) (e : ℝ) (j n : ℕ)
    (χ : ℝ → ℂ) (s : Params) (U : ℝ) (hU : U ∉ Icc c d) (θ W : ℝ) :
    harmonicFamily e j χ H n s θ U W = 0 := by
  have hz (z g : ℝ) : H ((W,z,U),g) = 0 :=
    hh.outside (fun hp => hU hp.2.2) g
  change (↑(_ : ℝ):ℂ) * (∫ z in (1/2:ℝ)..2,
    ∫ g in (-2:ℝ)..2, H ((W,z,U),g) * _ * _ * _ * _) = 0
  simp only [hz,zero_mul,mul_zero,intervalIntegral.integral_zero]

end Flandrin.OpposingTemporal.Stationary.Low
