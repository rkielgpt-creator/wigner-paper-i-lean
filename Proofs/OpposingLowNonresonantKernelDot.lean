module
public import OpposingLowNonresonantPacketDot
public import OpposingLowAngleBound

@[expose] public section

/-! # Finite g-interval operator bound and exact energy kernel

Reuse the author's actual L² angular mean theorem for any finite
interval by clamped affine change of variable. This is a norm
estimate on the integrated operator, not a pointwise kernel bound.
The actual z,g kernel interchange is the author's compact Fubini
theorem. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingCutoff Flandrin.OpposingByParts Flandrin.OpposingTemporal
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d l r C β δ μ : ℝ}

theorem nonres_interval_bound_dot {F : ℝ → ℝ → ℝ → ℂ}
    (hlr : l<r) (hj : jointly F) {S : Set ℝ} (hs : IsCompact S)
    (hz : ∀ U∉S, ∀ g W, F g U W=0)
    (hC : 0≤C) (hb : ∀ g∈Icc l r, Bound a b (F g) C) :
    Bound a b (fun U W=>∫ g in l..r, F g U W) ((r-l)*C) := by
  let k := (r-l)/(2*Real.pi)
  have hk : 0<k := div_pos (sub_pos.mpr hlr) (by positivity)
  have hkr : k*(2*Real.pi)=r-l := div_mul_cancel₀ _ (by positivity)
  let clamp (t : ℝ) := max l (min r (l+k*t))
  have hclamp (t : ℝ) : clamp t∈Icc l r :=
    ⟨le_max_left _ _,max_le hlr.le (min_le_left _ _)⟩
  have he (t : ℝ) (ht : t∈[[0,2*Real.pi]]) : clamp t=l+k*t := by
    rw [uIcc_of_le (by positivity : (0:ℝ)≤2*Real.pi)] at ht
    have hlo : l≤l+k*t := le_add_of_nonneg_right (mul_nonneg hk.le ht.1)
    have hhi : l+k*t≤r := by
      have h := mul_le_mul_of_nonneg_left ht.2 hk.le
      rw [hkr] at h
      linarith
    simp [clamp,min_eq_right hhi,max_eq_right hlo]
  let G (t U W : ℝ) := F (clamp t) U W
  have hG : jointly G := by
    unfold jointly G
    exact hj.comp (show Continuous (fun p : Physical=>(clamp p.1,p.2.1,p.2.2)) by
      unfold clamp
      fun_prop)
  have hMean := hG.mean_bound hs (fun U hU t W=>hz U hU (clamp t) W)
    hC (fun t=>hb (clamp t) (hclamp t))
  have hScaled := hMean.const ((r-l:ℝ):ℂ)
  rw [Complex.norm_of_nonneg (sub_nonneg.mpr hlr.le)] at hScaled
  have hEq : (fun U W=>((r-l:ℝ):ℂ)*angularMean G U W)=
      fun U W=>∫ g in l..r, F g U W := by
    funext U W
    unfold angularMean G
    have hI : (∫ t in 0..2*Real.pi, F (clamp t) U W)=
        ∫ t in 0..2*Real.pi, F (l+k*t) U W :=
      intervalIntegral.integral_congr (fun t ht=>by rw [he t ht])
    rw [hI,← mul_assoc]
    have hcast : ((r-l:ℝ):ℂ)*((2*Real.pi:ℝ):ℂ)⁻¹=(k:ℂ) := by
      unfold k
      push_cast
      rw [div_eq_mul_inv]
    rw [hcast,← Complex.real_smul]
    have hR : l+k*(2*Real.pi)=r := by linarith [hkr]
    simpa only [mul_zero,add_zero,hR] using
      (intervalIntegral.smul_integral_comp_add_mul (a:=(0:ℝ)) (b:=2*Real.pi)
        (f:=fun g : ℝ => F g U W) (c:=k) (d:=l))
  rw [hEq] at hScaled
  exact hScaled

def nonresIntegrandDot (β : ℝ) (s : Params) (F : VAmplitude) (x : VPoint) :=
  F x*wave (lowNonresPhaseDot β s x.1.2.1 x.1.2.2 x.1.1 x.2)

/-- Only the support of the actual amplitude has positive z. Outside
that closed box the integrand is identically zero locally, so no
spurious global phase denominator condition is needed. -/
theorem nonres_integrand_continuous_dot {s : Params} (hb : 0<β) (hq : 0<s.q)
    {F : VAmplitude} (hF : Continuous F)
    (hZ : ∀ x : VPoint, x.1.2.1∉Icc (1/2:ℝ) 2 → F x=0) :
    Continuous (nonresIntegrandDot β s F) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x.1.2.1∈Icc (1/2:ℝ) 2
  · have hz : 0<x.1.2.1 := by linarith [hx.1]
    have hphase : ContinuousAt
        (fun y : VPoint=>lowNonresPhaseDot β s y.1.2.1 y.1.2.2 y.1.1 y.2) x := by
      unfold lowNonresPhaseDot angularPhaseInGamma angularT
      fun_prop (disch := positivity)
    exact hF.continuousAt.mul (wave_continuous.continuousAt.comp hphase)
  · have hP : Continuous (fun y : VPoint=>y.1.2.1) := by fun_prop
    have hn : ∀ᶠ y : VPoint in 𝓝 x, y.1.2.1∉Icc (1/2:ℝ) 2 :=
      hP.continuousAt (isClosed_Icc.isOpen_compl.mem_nhds hx)
    have he : nonresIntegrandDot β s F =ᶠ[𝓝 x] (fun _=>(0:ℂ)) := by
      filter_upwards [hn] with y hy
      simp [nonresIntegrandDot,hZ y hy]
    exact continuousAt_const.congr_of_eventuallyEq he

def nonresGKernelDot (β : ℝ) (s : Params) (F : VAmplitude) (g U W : ℝ) :=
  ((s.lambda*s.rho:ℝ):ℂ)*∫ z in (1/2:ℝ)..2, nonresIntegrandDot β s F ((W,z,U),g)

def nonresIntegratedDot (β : ℝ) (s : Params) (F : VAmplitude) (l r U W : ℝ) :=
  ((s.lambda*s.rho:ℝ):ℂ)*
    ∫ z in (1/2:ℝ)..2, ∫ g in l..r, nonresIntegrandDot β s F ((W,z,U),g)

theorem nonres_g_kernel_joint_dot {s : Params} {F : VAmplitude}
    (h : Continuous (nonresIntegrandDot β s F)) :
    jointly (nonresGKernelDot β s F) := by
  have hG : Continuous (fun x : Physical × ℝ =>
      nonresIntegrandDot β s F ((x.1.2.2,x.2,x.1.2.1),x.1.1)) :=
    h.comp (by fun_prop)
  have hi : Continuous (fun x : Physical =>
      ∫ z in (1/2:ℝ)..2, nonresIntegrandDot β s F ((x.2.2,z,x.2.1),x.1)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f:=fun x : Physical=>fun z : ℝ=>nonresIntegrandDot β s F ((x.2.2,z,x.2.1),x.1))
      hG continuous_const
  exact continuous_const.mul hi

theorem nonres_integrated_swap_dot {s : Params} {F : VAmplitude}
    (hlr : l≤r) (h : Continuous (nonresIntegrandDot β s F)) :
    nonresIntegratedDot β s F l r = fun U W=>∫ g in l..r, nonresGKernelDot β s F g U W := by
  funext U W
  unfold nonresIntegratedDot nonresGKernelDot
  rw [intervalIntegral.integral_const_mul]
  congr 1
  exact swap_interval (by norm_num : (1/2:ℝ)≤2) hlr
    (h.comp (show Continuous (fun p : ℝ×ℝ=>((W,p.1,U),p.2)) by fun_prop))

/-- For fixed g, this is literally the author's original temporal
kernel with an already damped amplitude. Never call attach here. -/
theorem nonres_g_kernel_author_dot {s : Params} {F : VAmplitude} {g : ℝ}
    (hp : Panel a b c d r)
    (hb : Band β δ μ) (hv : Valid δ (withG s g))
    (hF : ∀ p : Physical, p∉basicBox a b c d → F (p,g)=0) :
    nonresGKernelDot β s F g =
      original (1/2) 2 s.lambda s.rho
        (temporalPhase ((withG s g).alphaZ β) ((withG s g).gammaZ β)
          (withG s g).field s.rho) (fun z W U=>F ((W,z,U),g)) := by
  funext U W
  unfold nonresGKernelDot original
  congr 1
  apply intervalIntegral.integral_congr
  intro z hz
  rw [uIcc_of_le (by norm_num : (1/2:ℝ)≤2)] at hz
  by_cases hA : F ((W,z,U),g)=0
  · simp [nonresIntegrandDot,hA]
  have hbox : (W,z,U)∈basicBox a b c d := by
    by_contra h
    exact hA (hF (W,z,U) h)
  have hU : 0≤U := ((hp.margin.trans hp.right).trans_le hbox.2.2.1).le
  have hW : 0≤W := ((hp.margin.trans hp.left).trans_le hbox.1.1).le
  have hz' := (hp.box hbox).2.1
  have he : lowNonresPhaseDot β s z U W g =
      s.lambda*(withG s g).phase β z W U :=
    lowNonres_author_phase_eq_dot hb hv hz' hU hW
  rw [(withG s g).phase_eq] at he
  exact congrArg (fun t => F ((W,z,U),g)*wave t) he

#print axioms nonres_interval_bound_dot
#print axioms nonres_integrand_continuous_dot
#print axioms nonres_g_kernel_joint_dot
#print axioms nonres_integrated_swap_dot
#print axioms nonres_g_kernel_author_dot
end Flandrin.OpposingTemporal.Stationary.Low
