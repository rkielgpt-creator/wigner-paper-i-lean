module
public import OpposingLowNonresonantBoundDot
public import OpposingLowJoint

@[expose] public section

/-! # Literal angular mean of the nonresonant low-energy shell

The existing author angular averaging is applied to the actual
physical kernel with its complete scalar, Gaussian and harmonic.
We prove joint continuity without the resonant Scene restriction.
The fixed-angle estimate is uniform in every harmonic, and no
angular-cancellation assumption is needed in this nonresonant range. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingCutoff Flandrin.OpposingByParts Flandrin.OpposingTemporal
open scoped ContDiff Interval Topology
attribute [local instance] Measure.Subtype.measureSpace

variable {e a b c d r δ μ δ₀ L : ℝ}

theorem nonres_angle_pars_dot (s : Params) :
    Continuous (fun θ=>nonresParsDot (withAngle s θ)) := by
  simp only [nonresParsDot,withAngle,Params.scales,Params.trig]
  fun_prop

theorem nonres_joint_g_dot (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ)
    (hd8 : δ₀≤1/(8*shearB e))
    {s : Params} (hs : Shell δ₀ L s) (j : ℕ)
    {χ : ℝ → ℂ} {H : VAmplitude}
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H) :
    Continuous (fun x : ℝ × VPoint =>
      atG e j χ H (withAngle s x.1) x.2.1 x.2.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x.2.1∈basicBox a b c d
  · have hz : 0<x.2.1.2.1 := lt_of_lt_of_le (by norm_num) hx.2.1.1
    have hP : ContinuousAt (fun y : ℝ × VPoint=>(nonresParsDot (withAngle s y.1),y.2)) x :=
      ((nonres_angle_pars_dot s).comp continuous_fst).continuousAt.prodMk_nhds continuous_snd.continuousAt
    have hm := nonresPars_mem_dot hb hd hd8 (hs.angle x.1)
    have hf := (nonres_source_smooth_dot hp hb hd hd8 j hχ hh
      (x:=(nonresParsDot (withAngle s x.1),x.2)) hm).continuousAt
    have he : (fun y : ℝ × VPoint=>source e j χ H (Pars (withAngle s y.1),y.2)) =
        fun y=>source e j χ H (nonresParsDot (withAngle s y.1),y.2) :=
      funext fun y=>source_nonresPars_eq_dot e j χ H (withAngle s y.1) y.2
    unfold atG
    change ContinuousAt (fun y : ℝ × VPoint =>
      source e j χ H (Pars (withAngle s y.1),y.2) *
        wave (realPhase (shearB e) (withAngle s y.1) y.2.1 y.2.2)) x
    have ht : ContinuousAt (fun y : ℝ × VPoint =>
        source e j χ H (Pars (withAngle s y.1),y.2)) x := by
      rw [he]
      exact hf.comp (f:=fun y : ℝ × VPoint=>(nonresParsDot (withAngle s y.1),y.2)) hP
    exact ht.mul (wave_continuous.continuousAt.comp
      (angle_phase (zero_lt_one.trans_le hb.base) hs.q hz))
  · have hi : IsClosed (basicBox a b c d) :=
      isClosed_Icc.prod (isClosed_Icc.prod isClosed_Icc)
    apply (continuousAt_const (y:=(0:ℂ))).congr
    have hn : ∀ᶠ y : ℝ × VPoint in 𝓝 x, y.2.1∉basicBox a b c d :=
      (continuous_fst.comp continuous_snd).continuousAt (hi.isOpen_compl.mem_nhds hx)
    filter_upwards [hn] with y hy
    symm
    unfold atG
    apply mul_eq_zero_of_left
    apply source_zero
    exact hh.outside hy _

/-- Actual joint continuous harmonic family on both unbalanced
detuning tails. No assumption q <= K*eta. -/
theorem nonres_harmonic_joint_dot (hp : Panel a b c d r)
    (hb : Band (shearB e) δ μ) (hd : 2*δ₀≤δ)
    (hd8 : δ₀≤1/(8*shearB e))
    {s : Params} (hs : Shell δ₀ L s) (j n : ℕ)
    {χ : ℝ → ℂ} {H : VAmplitude}
    (hχ : ContDiff ℝ ∞ χ) (hh : ChartMask a b c d H) :
    jointly (harmonicFamily e j χ H n s) := by
  let G (x : Physical) (z g : ℝ) :=
    atPhysicalG e j χ H n (withAngle s x.1) (x.2.2,z,x.2.1) g
  have hg : Continuous (fun y : (Physical × ℝ) × ℝ=>G y.1.1 y.1.2 y.2) := by
    let f (y : (Physical × ℝ) × ℝ) : ℝ × VPoint :=
      (y.1.1.1,(y.1.1.2.2,y.1.2,y.1.1.2.1),y.2)
    have hf : Continuous f := by unfold f; fun_prop
    have he : (fun y : (Physical × ℝ) × ℝ=>G y.1.1 y.1.2 y.2) = fun y=>
        wave (-(n:ℝ)*y.1.1.1) *
          atG e j χ H (withAngle s (f y).1) (f y).2.1 (f y).2.2 := by
      funext y
      exact nonres_exact_g_dot hp hb hd j n hh (hs.angle _) _ _
    rw [he]
    exact (wave_continuous.comp (show Continuous (fun y : (Physical × ℝ) × ℝ=>
      -(n:ℝ)*y.1.1.1) by fun_prop)).mul ((nonres_joint_g_dot hp hb hd hd8 hs j hχ hh).comp hf)
  have hz : Continuous (fun y : Physical × ℝ=>∫ g in (-2:ℝ)..2,G y.1 y.2 g) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun y : Physical × ℝ=>G y.1 y.2) hg continuous_const
  have ha : Continuous (fun x : Physical=>
      ∫ z in (1/2:ℝ)..2,∫ g in (-2:ℝ)..2,G x z g) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun x z=>∫ g in (-2:ℝ)..2,G x z g) hz continuous_const
  exact (continuous_const (y:=((s.lambda*s.rho:ℝ):ℂ))).mul ha

/-- Literal (6.11) after the actual angular mean. All physical
normalization factors and the harmonic are part of harmonicFamily.
The common constant depends on N and fixed cutoffs/panel only, not
on R,q,eta,rho, or n. -/
theorem nonresonant_shell_dot (hp : Panel a b c d r) (e : ℝ) :
    ∃ δ₀ K0 : ℝ, 0<δ₀ ∧ 0<K0 ∧
      ∀ (N j : ℕ) (L : ℝ) (χ : ℝ → ℂ) (H : VAmplitude),
        ContDiff ℝ ∞ χ → ChartMask a b c d H →
        ∃ C : ℝ, 1≤C ∧ ∀ s : Params, Shell δ₀ L s →
          K0*s.rho≤s.eta → (s.eta≤s.q/64 ∨ 32*s.q≤s.eta) → ∀ n : ℕ,
          Bound a b (angularMean (harmonicFamily e j χ H n s))
            (C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N) := by
  obtain ⟨v,K0,hv,hK,hFixed⟩ := nonresonant_shell_fixed_angle_dot hp e
  obtain ⟨δ,μ,hb⟩ := band_exists (shear_pos e)
  let δ₀ := min v (min (δ/2) (1/(8*shearB e)))
  have hdv : δ₀≤v := min_le_left _ _
  have hd8 : δ₀≤1/(8*shearB e) := (min_le_right _ _).trans (min_le_right _ _)
  have hd : 2*δ₀≤δ := by
    have hh : δ₀≤δ/2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hβ0 : 0<shearB e := zero_lt_one.trans_le (shear_pos e)
  have hd0 : 0<δ₀ := lt_min hv (lt_min (half_pos hb.radius) (by positivity))
  refine ⟨δ₀,K0,hd0,hK,?_⟩
  intro N j L χ H hχ hh
  obtain ⟨C,hC,hFixed'⟩ := hFixed N j L χ H hχ hh
  refine ⟨C,hC,?_⟩
  intro s hs hin hband n
  let clamp (θ : ℝ) := max 0 (min (2*Real.pi) θ)
  let F := harmonicFamily e j χ H n s
  let G (θ U W : ℝ) := F (clamp θ) U W
  have hF : jointly F := nonres_harmonic_joint_dot hp hb hd hd8 hs j n hχ hh
  have hG : jointly G := by
    unfold jointly G
    exact hF.comp (show Continuous (fun p : Physical=>(clamp p.1,p.2.1,p.2.2)) by
      unfold clamp
      fun_prop)
  have hcl (θ : ℝ) : |clamp θ|≤2*Real.pi := by
    have h0 : 0≤clamp θ := le_max_left _ _
    rw [abs_of_nonneg h0]
    exact max_le (by positivity) (min_le_left _ _)
  have ht (θ : ℝ) : Bound a b (G θ)
      (C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N) := by
    exact hFixed' (withAngle s (clamp θ)) ((hs.angle _).extend hdv)
      hin hband (hcl θ) n
  have hz (U : ℝ) (hU : U∉Icc c d) (θ W : ℝ) : G θ U W=0 :=
    hh.zero_family e j n χ s U hU (clamp θ) W
  have hC0 : 0≤C*(√s.lambda*s.rho)/(1+nonresRateDot s)^N :=
    div_nonneg (mul_nonneg (zero_le_one.trans hC)
      (mul_nonneg (sqrt_nonneg _) hs.rho.le))
      (pow_nonneg (add_nonneg zero_le_one (nonres_rate_pos_dot hs).le) _)
  have hMean := hG.mean_bound (isCompact_Icc (a:=c) (b:=d)) hz hC0 ht
  have he : angularMean G=angularMean F := by
    funext U W
    unfold angularMean G
    congr 1
    apply intervalIntegral.integral_congr
    intro θ hθ
    rw [uIcc_of_le (by positivity : (0:ℝ)≤2*Real.pi)] at hθ
    have hc : clamp θ=θ := by simp [clamp,min_eq_right hθ.2,max_eq_right hθ.1]
    change F (clamp θ) U W = F θ U W
    rw [hc]
  rw [he] at hMean
  exact hMean

#print axioms nonres_angle_pars_dot
#print axioms nonres_joint_g_dot
#print axioms nonres_harmonic_joint_dot
#print axioms nonresonant_shell_dot
end Flandrin.OpposingTemporal.Stationary.Low
