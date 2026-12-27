module
public import OpposingOffPhase

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {a b c d r δ μ ε L e : ℝ} {s : Params} {H : VAmplitude} {χ : ℝ → ℂ}

/-- Integrate a uniform bound on the Fourier transform in W over
one of the compact parameter intervals. -/
theorem swap_bound {C : ℝ} {F : ℝ → ℝ → ℂ} (hcd : c ≤ d)
    (hf : Continuous (Function.uncurry F))
    (h : ∀ y ∈ Icc c d, ‖∫ x in a..b, F x y‖ ≤ C) :
    ‖∫ x in a..b, ∫ y in c..d, F x y‖ ≤ C * (d-c) := by
  rw [swap_intervals a b c d hf]
  have he (y : ℝ) (hy : y ∈ Ι c d) : ‖∫ x in a..b, F x y‖ ≤ C := by
    have hy' := uIoc_subset_uIcc hy
    rw [uIcc_of_le hcd] at hy'
    exact h y hy'
  simpa only [abs_of_nonneg (sub_nonneg.mpr hcd),mul_comm] using
    intervalIntegral.norm_integral_le_of_norm_le_const he

theorem fixed_shell (hp : Panel a b c d r) (hb : Band (shearB e) δ μ)
    (hd : 2*ε ≤ δ) (hs : ε ≤ 1/(8*shearB e)) (hv : Shell ε L s)
    (j n : ℕ) (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H)
    (U ξ : ℝ) {B : ℝ}
    (h : ∀ z ∈ Icc (1/2:ℝ) 2, ∀ g : ℝ,
      ‖∫ w in a..b, atG e j χ H s (w,z,U) g * wave (2*π*ξ*inputScale s*w)‖ ≤ B) :
    ‖∫ w in a..b, resonantShell e j χ H n s U w * wave (2*π*ξ*inputScale s*w)‖ ≤
      (s.lambda*s.rho) * (B*6) := by
  let G (w z g : ℝ) := atG e j χ H s (w,z,U) g * wave (2*π*ξ*inputScale s*w)
  have hc : Continuous (fun x : Plane × ℝ => G x.1.1 x.1.2 x.2) := by
    have ht := nonres_joint_g_dot hp hb hd hs hv j hχ hh
    have he : withAngle s s.theta = s := by cases s; rfl
    have hv' := ht.comp (show Continuous (fun x : Plane × ℝ =>
      (s.theta, (x.1.1,x.1.2,U),x.2)) by fun_prop)
    simp only [Function.comp_def,he] at hv'
    exact hv'.mul (wave_continuous.comp (show Continuous
      (fun x : Plane × ℝ => 2*π*ξ*inputScale s*x.1.1) by fun_prop))
  have hz : Continuous (fun p : Plane => ∫ g in (-2:ℝ)..2, G p.1 p.2 g) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun p : Plane => G p.1 p.2) hc continuous_const
  have hx (z : ℝ) (hz' : z ∈ Icc (1/2:ℝ) 2) :
      ‖∫ w in a..b, ∫ g in (-2:ℝ)..2, G w z g‖ ≤ B*(2-(-2)) :=
    swap_bound (F:=fun w g => G w z g) (by norm_num)
      (hc.comp (show Continuous (fun p : Plane => ((p.1,z),p.2)) by fun_prop))
      (fun g _ => h z hz' g)
  have h' := swap_bound (F:=fun w z => ∫ g in (-2:ℝ)..2, G w z g)
    (by norm_num : (1/2:ℝ) ≤ 2) hz hx
  have h₀ : 0 ≤ s.lambda*s.rho := mul_nonneg
    (mul_nonneg (zero_le_one.trans hv.R) hv.q.le) hv.rho.le
  have hEq (w : ℝ) :
      resonantShell e j χ H n s U w * wave (2*π*ξ*inputScale s*w) =
      (↑(s.lambda*s.rho):ℂ) * (wave (-(n:ℝ)*s.theta) *
        ∫ z in (1/2:ℝ)..2, ∫ g in (-2:ℝ)..2, G w z g) := by
    simp only [G,resonantShell,nonres_exact_g_dot hp hb hd j n hh hv,
      intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,mul_assoc]
  simp only [hEq,intervalIntegral.integral_const_mul]
  rw [norm_mul,norm_mul,norm_wave,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h₀]
  apply mul_le_mul_of_nonneg_left _ h₀
  exact h'.trans_eq (by ring)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable
