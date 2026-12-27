module
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

@[expose] public section

/-!
Analytic parametrization of a regular boundary arc by the direction of a ray.
Normalize by the base point before taking logarithms, so the principal cut
places no restriction on the initial angle.
-/

noncomputable section
namespace Wigner.Oval
open Filter Topology

theorem local_ray_chart {p : ℝ → ℂ} {c : ℂ} {a θ r : ℝ}
    (hp : AnalyticAt ℝ p a) (ht : (deriv p a / (p a - c)).im ≠ 0)
    (hr : 0 < r) (he : p a = c + (r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I)) :
    ∃ u : ℝ → ℝ, AnalyticAt ℝ u θ ∧ u θ = a ∧
      ∀ᶠ t in 𝓝 θ, ((p (u t) - c) / Complex.exp ((t:ℂ) * Complex.I)).im = 0 := by
  have hv : p a - c = (r:ℂ) * Complex.exp ((θ:ℂ) * Complex.I) := by
    rw [he,add_sub_cancel_left]
  have hv0 : p a - c ≠ 0 := by
    rw [hv]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  let q : ℝ → ℂ := fun b => (p b - c) / (p a - c)
  have hq : AnalyticAt ℝ q a :=
    (hp.fun_sub analyticAt_const).fun_div analyticAt_const hv0
  have hq0 : q a = 1 := div_self hv0
  have hs : q a ∈ Complex.slitPlane := by simp [hq0]
  have hlog : AnalyticAt ℂ Complex.log (q a) := analyticAt_id.clog hs
  have hl : AnalyticAt ℝ (fun b => Complex.log (q b)) a :=
    hlog.restrictScalars.fun_comp hq
  let X : ℝ → ℝ := fun b => θ + (Complex.log (q b)).im
  have hX : AnalyticAt ℝ X a :=
    analyticAt_const.fun_add ((Complex.imCLM.analyticAt _).fun_comp hl)
  have hx : X a = θ := by simp [X,hq0]
  have hq' : HasDerivAt q (deriv p a / (p a - c)) a :=
    (hp.differentiableAt.hasDerivAt.sub_const c).div_const _
  have hl' := hq'.clog_real hs
  rw [hq0,div_one] at hl'
  have hX' : deriv X a ≠ 0 := by
    have hh : HasDerivAt X (deriv p a / (p a - c)).im a :=
      (Complex.imCLM.hasFDerivAt.comp_hasDerivAt a hl').const_add θ
    rwa [hh.deriv]
  let u := hX.hasStrictDerivAt.localInverse _ _ _ hX'
  have hu : AnalyticAt ℝ u θ := hx ▸ hX.analyticAt_localInverse hX'
  have hu0 : u θ = a := by
    rw [←hx]
    exact (hX.hasStrictDerivAt.eventually_left_inverse hX').self_of_nhds
  have hi : ∀ᶠ t in 𝓝 θ, X (u t) = t := by
    rw [←hx]
    exact hX.hasStrictDerivAt.eventually_right_inverse hX'
  refine ⟨u,hu,hu0,?_⟩
  filter_upwards [hi] with t ht'
  have harg : θ + (q (u t)).arg = t := by
    rwa [← Complex.log_im]
  have hrepr : (‖q (u t)‖ : ℂ) * Complex.exp (((q (u t)).arg:ℂ) * Complex.I) =
      q (u t) := by
    rw [← circleMap_zero,circleMap_zero_norm_arg]
  have hid : p (u t) - c = ((r*‖q (u t)‖:ℝ):ℂ) * Complex.exp ((t:ℂ) * Complex.I) := by
    calc
      _ = q (u t) * (p a - c) := (div_mul_cancel₀ _ hv0).symm
      _ = _ := by
        rw [hv,Complex.ofReal_mul]
        have her : Complex.exp ((t:ℂ) * Complex.I) = Complex.exp ((θ:ℂ) * Complex.I) *
            Complex.exp (((q (u t)).arg:ℂ) * Complex.I) := by
          rw [← Complex.exp_add,← add_mul,← Complex.ofReal_add,harg]
        rw [her]
        conv_lhs => lhs; rw [← hrepr]
        ring
  rw [hid,mul_div_cancel_right₀ _ (Complex.exp_ne_zero _),Complex.ofReal_im]

#print axioms local_ray_chart

end Wigner.Oval
