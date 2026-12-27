module
public import OpposingLowResonant

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff Flandrin.OpposingByParts
variable {ι : Type} {β a b c d r δ μ A ε η K : ℝ}

variable {L V δ₀ e : ℝ} {s : Params} {χ : ℝ → ℂ} {H : VAmplitude} {p : Physical} {g : ℝ}

theorem swap_intervals {F : ℝ → ℝ → ℂ} (a b c d : ℝ)
    (h : Continuous (Function.uncurry F)) :
    (∫ x in a..b, ∫ y in c..d, F x y) =
      ∫ y in c..d, ∫ x in a..b, F x y := by
  apply intervalIntegral_intervalIntegral_swap
  exact (h.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem swap_three {F : ℝ → ℝ → ℝ → ℂ}
    (h : Continuous (fun p : Plane × ℝ => F p.1.1 p.1.2 p.2)) :
    (∫ x in 0..2*Real.pi, ∫ y in (1/2:ℝ)..2, ∫ z in (-2:ℝ)..2, F x y z) =
      ∫ y in (1/2:ℝ)..2, ∫ z in (-2:ℝ)..2, ∫ x in 0..2*Real.pi, F x y z := by
  have hi : Continuous (fun p : Plane => ∫ z in (-2:ℝ)..2, F p.1 p.2 z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun p : Plane => F p.1 p.2) h continuous_const
  rw [swap_intervals _ _ _ _ (F:=fun x y => ∫ z in (-2:ℝ)..2, F x y z) hi]
  apply intervalIntegral.integral_congr
  intro y _
  exact swap_intervals _ _ _ _ (F:=fun x z => F x y z)
    (h.comp (show Continuous (fun p : Plane => ((p.1,y),p.2)) by fun_prop))

theorem Domain.inner_angle (h : Domain e a b c d r δ μ δ₀ K V) (j n : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (hs : Shell δ₀ L s) (hc : Scene s K) (U W : ℝ) :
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
      exact h.exact_g j n hh (hs.angle _) (hc.angle _) _ _
    rw [he]
    exact (wave_continuous.comp (show Continuous (fun y : Plane × ℝ =>
      -(n:ℝ)*y.1.1) by fun_prop)).mul ((h.joint_g j hχ hh hs hc).comp hf)
  change ((2*Real.pi:ℝ):ℂ)⁻¹ * (∫ θ in 0..2*Real.pi,
    (↑(s.lambda*s.rho):ℂ) * ∫ z in (1/2:ℝ)..2, ∫ g in (-2:ℝ)..2, G θ z g) = _
  rw [intervalIntegral.integral_const_mul,swap_three (F:=G) hg,mul_left_comm]
  simp only [intervalIntegral.integral_const_mul,G]

end Flandrin.OpposingTemporal.Stationary.Low
