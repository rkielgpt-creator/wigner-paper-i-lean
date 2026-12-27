module
public import OpposingLowPhysicalBound
public import OpposingLowUniformSmallScalesDot

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingTemporal Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

/-- Interchange the angular and two physical integrals on the entire
low shell, without a comparability assumption on q and η. -/
theorem inner_angle_low (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ)
    (hd8 : δ₀≤1/(8*shearB e)) (j n : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (U W : ℝ) :
    angularMean (harmonicFamily e j χ H n s) U W =
      (↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2, ∫ g in (-2:ℝ)..2,
      ((2*Real.pi:ℝ):ℂ)⁻¹ * ∫ θ in 0..2*Real.pi,
        atPhysicalG e j χ H n (withAngle s θ) (W,z,U) g := by
  let G (θ z g : ℝ) := atPhysicalG e j χ H n (withAngle s θ) (W,z,U) g
  have hg : Continuous (fun y : Plane × ℝ => G y.1.1 y.1.2 y.2) := by
    let f (y : Plane × ℝ) : ℝ × VPoint := (y.1.1,(W,y.1.2,U),y.2)
    have hf : Continuous f := by unfold f; fun_prop
    have he : (fun y : Plane × ℝ => G y.1.1 y.1.2 y.2) = fun y =>
        wave (-(n:ℝ)*y.1.1) *
        atG e j χ H (withAngle s (f y).1) (f y).2.1 (f y).2.2 := by
      funext y
      exact nonres_exact_g_dot hp hb hd j n hh (hs.angle _) _ _
    rw [he]
    exact (wave_continuous.comp (show Continuous (fun y : Plane × ℝ =>
      -(n:ℝ)*y.1.1) by fun_prop)).mul ((nonres_joint_g_dot hp hb hd hd8 hs j hχ hh).comp hf)
  change ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in 0..2*Real.pi,
    (↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2, ∫ g in (-2:ℝ)..2, G θ z g) = _
  rw [intervalIntegral.integral_const_mul,swap_three (F:=G) hg,mul_left_comm]
  simp only [intervalIntegral.integral_const_mul,G]

theorem radial_eq_low (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ)
    (hd8 : δ₀≤1/(8*shearB e)) (j n : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) :
    radialKernel e j χ H n s = fun U W =>
      sphericalConstant * angularMean (harmonicFamily e j χ H n s) U W := by
  funext U W
  rw [inner_angle_low hp hb hd hd8 j n hχ hh hs]
  simp only [radialKernel,radialAt_eq hp hh (zero_le_one.trans hs.R) hs.q.le hs.rho.le]

theorem radial_input_zero (hh : ChartMask a b c d H) (e : ℝ)
    (j n : ℕ) (χ : ℝ → ℂ) (s : Params) (U W : ℝ)
    (hw : W ∉ Icc a b) :
    radialKernel e j χ H n s U W = 0 := by
  have hz (z g : ℝ) : H ((W,z,U),g) = 0 := hh.outside (fun hx => hw hx.1) g
  simp only [radialKernel,radialAt,hz,zero_mul,mul_zero,intervalIntegral.integral_zero]

/-- Bounds for a normalized angular mean transfer to the unscaled
harmonic energy operator on all square-integrable inputs. -/
theorem radial_lift_low (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ)
    (hd8 : δ₀≤1/(8*shearB e)) (j n : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) {C : ℝ} (hC : 0 ≤ C)
    (h : Bound a b (angularMean (harmonicFamily e j χ H n s)) C) :
    WholeBound (radialBand e j χ H n s) (‖sphericalConstant‖*C) := by
  have ha := h.const sphericalConstant
  rw [← radial_eq_low hp hb hd hd8 j n hχ hh hs] at ha
  have hl := ha.whole (by positivity) (radial_input_zero hh e j n χ s)
  have hR := zero_lt_one.trans_le hs.R
  have hi : 0 < inputScale s := by
    have := hs.q
    have := hs.rho
    unfold inputScale
    positivity
  exact hl.rescale hR hi (radial_chart hR hs.q hs.rho e j n χ H)

theorem radial_zero_low (e : ℝ) (j n : ℕ) (χ : ℝ → ℂ) (s : Params)
    (hz : ∀ x, H x = 0) {C : ℝ} (hC : 0 ≤ C) :
    WholeBound (radialBand e j χ H n s) C := by
  intro f _
  have hf : energyAction (radialBand e j χ H n s) f = 0 := by
    funext U
    simp [energyAction,radialBand,hz]
  rw [hf]
  refine ⟨MemLp.zero,?_⟩
  simpa [ltwo] using mul_nonneg hC (ltwo_nonneg f)

end Flandrin.OpposingTemporal.Stationary.Low
