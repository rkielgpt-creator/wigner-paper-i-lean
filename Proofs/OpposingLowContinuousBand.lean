module
public import OpposingLowRadialLift

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval Topology

variable {a b c d r e δ μ δ₀ L : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude}

theorem radial_continuous_low (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ)
    (hd8 : δ₀≤1/(8*shearB e)) (j n : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) :
    Continuous (Function.uncurry (radialBand e j χ H n s)) := by
  let F := harmonicFamily e j χ H n s
  have hj : jointly F := nonres_harmonic_joint_dot hp hb hd hd8 hs j n hχ hh
  have hc : Continuous (fun p : Plane => ∫ θ in 0..2*Real.pi, F θ p.1 p.2) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun p : Plane => fun θ => F θ p.1 p.2)
      (hj.comp (show Continuous (fun p : Plane × ℝ => (p.2,p.1.1,p.1.2)) by fun_prop))
      continuous_const
  have hr : Continuous (Function.uncurry (radialKernel e j χ H n s)) := by
    rw [radial_eq_low hp hb hd hd8 j n hχ hh hs]
    exact continuous_const.mul (continuous_const.mul hc)
  have hR := zero_lt_one.trans_le hs.R
  have hi : 0 < inputScale s := by
    have := hs.q
    have := hs.rho
    unfold inputScale
    positivity
  let h (p : Plane) : Plane := (p.1/s.R,p.2/inputScale s)
  have he : Function.uncurry (radialBand e j χ H n s) = fun p =>
      Function.uncurry (radialKernel e j χ H n s) (h p) /
        ((√s.R:ℂ)*(√(inputScale s):ℂ)) := by
    funext p
    simp only [Function.uncurry,h,radial_chart hR hs.q hs.rho,
      mul_div_cancel₀ _ hR.ne',mul_div_cancel₀ _ hi.ne']
    rw [mul_div_cancel_left₀ _ (by positivity)]
  rw [he]
  exact (hr.comp (show Continuous h by unfold h; fun_prop)).div_const _

end Flandrin.OpposingTemporal.Stationary.Low
