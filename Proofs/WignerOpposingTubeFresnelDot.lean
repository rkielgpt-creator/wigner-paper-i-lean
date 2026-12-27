module
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

/-! Actual one-dimensional Fresnel identity, used in manuscript §6.5
and the low-frequency quadratic coordinate of §6.7. The two limits
use the genuine Gaussian Fourier formula and dominated convergence,
not an assumed stationary-phase estimate. Fourier convention is
mathlib's exp(-2π i x ξ), so the dual phase contains 2π²/λ. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Filter Real Complex
open scoped FourierTransform InnerProductSpace Topology

def tubeFresnelB (L:ℝ) : ℂ := -(L:ℂ)*Complex.I/2

def tubeGaussianChirp (b:ℂ) (x:ℝ) : ℂ :=
  Complex.exp (-b*(x:ℂ)^2)

def tubeGaussianDual (b:ℂ) (ξ:ℝ) : ℂ :=
  Complex.exp (-(Real.pi:ℂ)^2*(ξ:ℂ)^2/b)

def tubeGaussianFactor (b:ℂ) : ℂ :=
  ((Real.pi:ℂ)/b)^(1/2:ℂ)

theorem tubeGaussianChirp_norm_le (b:ℂ) (hb:0≤b.re) (x:ℝ) :
    ‖tubeGaussianChirp b x‖≤1 := by
  unfold tubeGaussianChirp
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  have he : (-b*(x:ℂ)^2).re= -b.re*x^2 := by
    simp [pow_two,Complex.mul_re]
  rw [he]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hb) (sq_nonneg _)

theorem tubeGaussianDual_norm_le (b:ℂ) (hb:0≤b.re) (ξ:ℝ) :
    ‖tubeGaussianDual b ξ‖≤1 := by
  unfold tubeGaussianDual
  rw [Complex.norm_exp,Real.exp_le_one_iff]
  have he : (-(Real.pi:ℂ)^2*(ξ:ℂ)^2/b).re =
      (-(Real.pi^2*ξ^2)*b.re)/b.normSq := by
    simp [Complex.div_re,Complex.mul_re,pow_two]
  rw [he]
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hb)
    (Complex.normSq_nonneg _)

theorem tubeGaussianChirp_invFourier (b:ℂ) (hb:0<b.re) (ξ:ℝ) :
    𝓕⁻ (tubeGaussianChirp b) ξ=tubeGaussianFactor b*tubeGaussianDual b ξ := by
  rw [Real.fourierInv_eq']
  have h:=fourierIntegral_gaussian hb (2*(Real.pi:ℂ)*(ξ:ℂ))
  unfold tubeGaussianFactor tubeGaussianDual
  change _=((Real.pi:ℂ)/b)^(1/2:ℂ)*
    Complex.exp (-(Real.pi:ℂ)^2*(ξ:ℂ)^2/b)
  have he (x:ℝ):
      Complex.exp ((↑(2*Real.pi*⟪x,ξ⟫_ℝ))*Complex.I) • tubeGaussianChirp b x =
        Complex.exp (Complex.I*(2*(Real.pi:ℂ)*(ξ:ℂ))*(x:ℂ))*
          Complex.exp (-b*(x:ℂ)^2) := by
    unfold tubeGaussianChirp
    rw [smul_eq_mul]
    congr 1
    change Complex.exp (((2*Real.pi*(ξ*x):ℝ):ℂ)*Complex.I)=_
    push_cast
    congr 1
    ring
  simp_rw [he]
  rw [h]
  have hb0:b≠0:=fun e=>by simp [e] at hb
  rw [show -(2*(Real.pi:ℂ)*(ξ:ℂ))^2/(4*b)=
      -(Real.pi:ℂ)^2*(ξ:ℂ)^2/b by field_simp [hb0] <;> ring]

/-- Pairing through the actual inverse Fourier transform. Both
functions are integrable; the equation does not assume inversion
or assumed self-adjointness. -/
theorem tubeGaussianChirp_pair (H:ℝ→ℂ) (hH:Continuous H)
    (hI:Integrable H) (hF:Integrable (𝓕 H)) (b:ℂ) (hb:0<b.re) :
    (∫ x,H x*tubeGaussianChirp b x)=
      tubeGaussianFactor b*(∫ ξ,𝓕 H ξ*tubeGaussianDual b ξ) := by
  have hG:Integrable (tubeGaussianChirp b) := by
    unfold tubeGaussianChirp
    simpa using integrable_cexp_neg_mul_sq hb
  have hflip : (-innerₗ ℝ).flip= -innerₗ ℝ := by
    ext x y
    simp only [LinearMap.flip_apply,LinearMap.neg_apply,innerₗ_apply_apply]
  have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L:= -innerₗ ℝ) Real.continuous_fourierChar
    (continuous_inner.neg : Continuous fun p:ℝ×ℝ=> -⟪p.1,p.2⟫_ℝ)
    hF hG
  rw [hflip] at h
  change (∫ x,𝓕⁻ (𝓕 H) x • tubeGaussianChirp b x)=
    ∫ ξ,𝓕 H ξ • 𝓕⁻ (tubeGaussianChirp b) ξ at h
  rw [hH.fourierInv_fourier_eq hI hF] at h
  simp_rw [smul_eq_mul,tubeGaussianChirp_invFourier b hb] at h
  rw [h,←integral_const_mul]
  congr 1
  funext ξ
  ring

theorem tubeFresnelB_re (L:ℝ) : (tubeFresnelB L).re=0 := by
  unfold tubeFresnelB
  simp [Complex.div_re,Complex.mul_re]

theorem tubeFresnelB_im (L:ℝ) : (tubeFresnelB L).im= -L/2 := by
  unfold tubeFresnelB
  simp [Complex.div_im,Complex.mul_im]

theorem tubeFresnelB_ne_zero {L:ℝ} (hL:L≠0) : tubeFresnelB L≠0 := by
  intro h
  have hi:=tubeFresnelB_im L
  rw [h,Complex.zero_im] at hi
  exact hL (by linarith)

theorem tubeFresnelFactor_slit {L:ℝ} (hL:L≠0) :
    ((Real.pi:ℂ)/tubeFresnelB L)∈Complex.slitPlane := by
  apply Or.inr
  rw [Complex.div_im,Complex.ofReal_re,Complex.ofReal_im,tubeFresnelB_im]
  have hD:0<(tubeFresnelB L).normSq:=Complex.normSq_pos.mpr (tubeFresnelB_ne_zero hL)
  simp only [zero_mul,zero_div,zero_sub,neg_ne_zero]
  exact div_ne_zero
    (mul_ne_zero Real.pi_ne_zero (div_ne_zero (neg_ne_zero.mpr hL) (by norm_num))) hD.ne'

/-- Dominated pairing with an arbitrary uniformly bounded chirp family.
The parameter convergence is scalar, so neither Fourier expressions
nor complex branch calculation occur in the dominated convergence
elaboration. -/
theorem tube_dominated_pair_limit {ι:Type*} {l:Filter ι} [l.IsCountablyGenerated]
    (H:ℝ→ℂ) (hH:Integrable H) {k:ι→ℝ→ℂ} {k0:ℝ→ℂ}
    (hk:∀ t,Continuous (k t))
    (hbound:∀ᶠ t in l, ∀ x,‖k t x‖≤1)
    (hl:∀ x,Tendsto (fun t=>k t x) l (𝓝 (k0 x))) :
    Tendsto (fun t=>∫ x,H x*k t x) l (𝓝 (∫ x,H x*k0 x)) := by
  apply tendsto_integral_filter_of_dominated_convergence (bound:=fun x=>‖H x‖)
  · exact Filter.Eventually.of_forall (fun t=>hH.aestronglyMeasurable.mul (hk t).aestronglyMeasurable)
  · filter_upwards [hbound] with t ht
    exact Filter.Eventually.of_forall fun x=>by
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (ht x)
  · exact hH.norm
  · exact Filter.Eventually.of_forall fun x=>
      (tendsto_const_nhds : Tendsto (fun _ : ι=>H x) l (𝓝 (H x))).mul (hl x)

set_option maxHeartbeats 500000 in
/-- The exact complex chirp formula at purely imaginary Gaussian
parameter, justified by one-sided damped convergence on both sides. -/
theorem tubeFresnel_exact (H:ℝ→ℂ) (hH:Continuous H)
    (hI:Integrable H) (hF:Integrable (𝓕 H)) {L:ℝ} (hL:L≠0) :
    (∫ x,H x*tubeGaussianChirp (tubeFresnelB L) x)=
      tubeGaussianFactor (tubeFresnelB L)*
        (∫ ξ,𝓕 H ξ*tubeGaussianDual (tubeFresnelB L) ξ) := by
  let b0:=tubeFresnelB L
  let b:=fun t:ℝ=>(t:ℂ)+b0
  let F:=𝓝[>] (0:ℝ)
  haveI : NeBot F := by dsimp [F]; infer_instance
  have hb0:b0≠0:=tubeFresnelB_ne_zero hL
  have hbT:Tendsto b F (𝓝 b0) := by
    have ht:=((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).add
      (tendsto_const_nhds : Tendsto (fun _:ℝ=>b0) F (𝓝 b0))
    simpa [b,F] using ht
  have hpos:∀ᶠ t:ℝ in F,0<(b t).re := by
    have hm : Set.Ioi (0:ℝ)∈F := self_mem_nhdsWithin
    filter_upwards [hm] with t ht
    simpa [b,b0,tubeFresnelB_re] using ht
  have hleft:Tendsto (fun t=>∫ x,H x*tubeGaussianChirp (b t) x) F
      (𝓝 (∫ x,H x*tubeGaussianChirp b0 x)) := by
    apply tube_dominated_pair_limit H hI
    · intro t
      unfold tubeGaussianChirp
      fun_prop
    · filter_upwards [hpos] with t ht
      exact fun x=>tubeGaussianChirp_norm_le _ ht.le x
    · intro x
      have he:Continuous (fun z:ℂ=>tubeGaussianChirp z x) :=
        Complex.continuous_exp.comp (continuous_id.neg.mul continuous_const)
      exact (he.tendsto b0).comp hbT
  let K:ℝ→ℂ:=𝓕 H
  have hright:Tendsto (fun t=>∫ ξ,K ξ*tubeGaussianDual (b t) ξ) F
      (𝓝 (∫ ξ,K ξ*tubeGaussianDual b0 ξ)) := by
    apply tube_dominated_pair_limit K hF
    · intro t
      unfold tubeGaussianDual
      fun_prop
    · filter_upwards [hpos] with t ht
      exact fun ξ=>tubeGaussianDual_norm_le _ ht.le ξ
    · intro ξ
      have he:Tendsto (fun t=>-(Real.pi:ℂ)^2*(ξ:ℂ)^2/b t) F
          (𝓝 (-(Real.pi:ℂ)^2*(ξ:ℂ)^2/b0)) :=
        (tendsto_const_nhds : Tendsto (fun _ : ℝ=>-(Real.pi:ℂ)^2*(ξ:ℂ)^2) F
          (𝓝 (-(Real.pi:ℂ)^2*(ξ:ℂ)^2))).div hbT hb0
      exact (Complex.continuous_exp.tendsto _).comp he
  have hfactor:Tendsto (fun t=>tubeGaussianFactor (b t)) F (𝓝 (tubeGaussianFactor b0)) := by
    have hd:Tendsto (fun t=>(Real.pi:ℂ)/b t) F (𝓝 ((Real.pi:ℂ)/b0)) :=
      tendsto_const_nhds.div hbT hb0
    exact (continuousAt_cpow_const (b:=(1/2:ℂ)) (tubeFresnelFactor_slit hL)).tendsto.comp hd
  have heq:(fun t=>∫ x,H x*tubeGaussianChirp (b t) x)=ᶠ[F]
      (fun t=>tubeGaussianFactor (b t)*(∫ ξ,𝓕 H ξ*tubeGaussianDual (b t) ξ)) :=
    hpos.mono (fun t ht=>tubeGaussianChirp_pair H hH hI hF (b t) ht)
  exact tendsto_nhds_unique_of_eventuallyEq hleft (hfactor.mul hright) heq

theorem tubeFresnelFactor_norm {L:ℝ} (hL:L≠0) :
    ‖tubeGaussianFactor (tubeFresnelB L)‖=Real.sqrt (2*Real.pi/|L|) := by
  unfold tubeGaussianFactor
  rw [show (1/2:ℂ)=((1/2:ℝ):ℂ) by norm_num,Complex.norm_cpow_real,←Real.sqrt_eq_rpow,
    norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
  congr 1
  have hb : ‖tubeFresnelB L‖=|L|/2 := by
    unfold tubeFresnelB
    simp [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rw [hb]
  have h:=abs_ne_zero.mpr hL
  field_simp [h] <;> ring

theorem tubeFresnel_norm_bound (H:ℝ→ℂ) (hH:Continuous H)
    (hI:Integrable H) (hF:Integrable (𝓕 H)) {L:ℝ} (hL:L≠0) :
    ‖∫ x,H x*tubeGaussianChirp (tubeFresnelB L) x‖≤
      Real.sqrt (2*Real.pi/|L|)*(∫ ξ,‖𝓕 H ξ‖) := by
  rw [tubeFresnel_exact H hH hI hF hL,norm_mul,tubeFresnelFactor_norm hL]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply norm_integral_le_of_norm_le hF.norm
  exact Filter.Eventually.of_forall fun ξ=>by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (tubeGaussianDual_norm_le _
      (le_of_eq (tubeFresnelB_re L).symm) ξ)

#print axioms tubeGaussianChirp_invFourier
#print axioms tubeGaussianChirp_pair
#print axioms tubeFresnel_exact
#print axioms tubeFresnelFactor_norm
#print axioms tubeFresnel_norm_bound
end Wigner.Opposing.Tube
