module
public import OpposingOffIntegrate
public import OpposingCompRowScale

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d r δ μ ε L e : ℝ} {s : Params} {H : VAmplitude} {χ : ℝ → ℂ}

theorem radial_shell (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*ε ≤ δ) (hs : ε ≤ 1/(8*shearB e)) (hv : Shell ε L s)
    (j n : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (U ξ : ℝ) {B : ℝ}
    (h : ∀ θ : ℝ, ∀ z ∈ Icc (1/2:ℝ) 2, ∀ g : ℝ,
      ‖∫ w in a..b, atG e j χ H (withAngle s θ) (w,z,U) g *
        wave (2*π*ξ*inputScale s*w)‖ ≤ B) :
    ‖∫ w, radialKernel e j χ H n s U w * wave (2*π*ξ*inputScale s*w)‖ ≤
      ‖sphericalConstant‖ * (s.lambda*s.rho * (B*6)) := by
  let F (w θ : ℝ) := harmonicFamily e j χ H n s θ U w * wave (2*π*ξ*inputScale s*w)
  have hc : Continuous (Function.uncurry F) := by
    have hh' := nonres_harmonic_joint_dot hp hb hd hs hv j n hχ hh
    unfold jointly at hh'
    exact (hh'.comp (show Continuous (fun p : Plane => (p.2,U,p.1)) by fun_prop)).mul
      (wave_continuous.comp (show Continuous (fun p : Plane => 2*π*ξ*inputScale s*p.1) by fun_prop))
  have h₁ (θ : ℝ) (_ : θ ∈ Icc 0 (2*π)) :
      ‖∫ w in a..b, F w θ‖ ≤ s.lambda*s.rho * (B*6) :=
    fixed_shell hp hb hd hs (hv.angle θ) j n hχ hh U ξ (h θ)
  have h₂ := swap_bound (F:=F) (by positivity : 0 ≤ 2*π) hc h₁
  have he (w : ℝ) :
      radialKernel e j χ H n s U w * wave (2*π*ξ*inputScale s*w) =
      sphericalConstant * (((2*π:ℝ):ℂ)⁻¹ * ∫ θ in 0..2*π, F w θ) := by
    rw [radial_eq_low hp hb hd hs j n hχ hh hv]
    simp only [F,angularMean,intervalIntegral.integral_mul_const,mul_assoc]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=Icc a b)
    (f:=fun w => radialKernel e j χ H n s U w * wave (2*π*ξ*inputScale s*w))
    (fun w hw => mul_eq_zero_of_left (radial_input_zero hh e j n χ s U w hw) _),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hp.input]
  simp only [he,intervalIntegral.integral_const_mul]
  rw [norm_mul,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < 2*π)]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [inv_mul_le_iff₀ (by positivity : 0 < 2*π)]
  exact h₂.trans_eq (by ring)

theorem radial_cost {C : ℝ} (hC : 0 ≤ C) (hq : 0 < s.q) (hr : 0 < s.rho)
    (hR : 0 < s.R) (ξ : ℝ) :
    ‖sphericalConstant‖ * (s.lambda*s.rho * (C/(s.M*size s ξ)^3 * 6)) ≤
      (6*‖sphericalConstant‖*C) / (s.rho*s.M^2*(1+|ξ| * s.q)) := by
  have hM : 0 < s.M := by unfold Params.M Params.lambda; positivity
  have ht := size_one hq.le ξ
  have ht' := zero_lt_one.trans_le ht
  have hr' : s.lambda*s.rho = s.M / s.rho := by unfold Params.M; field_simp
  rw [hr']
  calc
    _ = 6*‖sphericalConstant‖*C / (s.rho*s.M^2*size s ξ^3) := by field_simp
    _ ≤ 6*‖sphericalConstant‖*C / (s.rho*s.M^2*size s ξ) := by
      gcongr
      exact le_self_pow₀ ht (by norm_num)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
