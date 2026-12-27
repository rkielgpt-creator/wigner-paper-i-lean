module
public import WignerOpposingTubeFresnelDot
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! Scaled Cauchy–Schwarz and Plancherel exactly as required in
the stationary angular chart (§6.5): Fourier L¹ is controlled by
the L² amplitude and first derivative with independent scale p. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Real Complex
open scoped FourierTransform SchwartzMap ENNReal

def tubeFourierWeight (p ξ:ℝ) : ℝ :=
  Real.sqrt (1+(ξ/p)^2)

theorem tubeFourierWeight_pos (p ξ:ℝ) : 0<tubeFourierWeight p ξ :=
  Real.sqrt_pos.2 (by positivity)

theorem tubeFourierWeight_sq (p ξ:ℝ) : tubeFourierWeight p ξ^2=1+(ξ/p)^2 :=
  Real.sq_sqrt (by positivity)

theorem tubeFourierWeight_continuous (p:ℝ) : Continuous (tubeFourierWeight p) := by
  unfold tubeFourierWeight
  fun_prop

theorem tubeFourierWeight_inv_L2 {p:ℝ} (hp:0<p) :
    MemLp (fun ξ=> (tubeFourierWeight p ξ)⁻¹) 2 volume := by
  have hc:Continuous (fun ξ=> (tubeFourierWeight p ξ)⁻¹) :=
    (tubeFourierWeight_continuous p).inv₀ (fun ξ=>(tubeFourierWeight_pos p ξ).ne')
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  have he (ξ:ℝ):((tubeFourierWeight p ξ)⁻¹)^2=(1+(p⁻¹*ξ)^2)⁻¹ := by
    rw [inv_pow,tubeFourierWeight_sq]
    congr 2
    ring
  simp_rw [he]
  exact integrable_inv_one_add_mul_sq (inv_ne_zero hp.ne')

theorem tubeFourierWeight_inv_sq_integral {p:ℝ} (hp:0<p) :
    (∫ ξ,((tubeFourierWeight p ξ)⁻¹)^2)=Real.pi*p := by
  have he (ξ:ℝ):((tubeFourierWeight p ξ)⁻¹)^2=(1+(p⁻¹*ξ)^2)⁻¹ := by
    rw [inv_pow,tubeFourierWeight_sq]
    congr 2
    ring
  simp_rw [he]
  rw [integral_univ_inv_one_add_mul_sq,abs_of_pos (inv_pos.2 hp),div_inv_eq_mul]

def tubeSchwartzDerivative (H:𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.derivCLM ℂ ℂ H

theorem tubeSchwartz_fourier_derivative (H:𝓢(ℝ,ℂ)) (ξ:ℝ) :
    𝓕 (tubeSchwartzDerivative H) ξ=(2*(Real.pi:ℂ)*Complex.I*(ξ:ℂ))*𝓕 H ξ := by
  have heq : (tubeSchwartzDerivative H : ℝ→ℂ)=deriv (H:ℝ→ℂ) :=
    funext fun v=>SchwartzMap.derivCLM_apply ℂ H v
  have hd : Integrable (deriv (H:ℝ→ℂ)) := by
    rw [←heq]
    exact (tubeSchwartzDerivative H).integrable
  have h:=congrFun (Real.fourier_deriv H.integrable H.differentiable hd) ξ
  simpa only [SchwartzMap.fourier_coe,heq,smul_eq_mul] using h

theorem tubeSchwartz_fourier_derivative_norm_sq (H:𝓢(ℝ,ℂ)) (ξ:ℝ) :
    ‖𝓕 (tubeSchwartzDerivative H) ξ‖^2=
      (2*Real.pi)^2*ξ^2*‖𝓕 H ξ‖^2 := by
  rw [tubeSchwartz_fourier_derivative]
  simp only [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos Real.pi_pos,Complex.norm_ofNat,mul_one,mul_pow,sq_abs]

theorem tubeFourier_weighted_sq (H:𝓢(ℝ,ℂ)) {p:ℝ} (hp:0<p) (ξ:ℝ) :
    (tubeFourierWeight p ξ*‖𝓕 H ξ‖)^2=
      ‖𝓕 H ξ‖^2+(2*Real.pi*p)⁻¹^2*‖𝓕 (tubeSchwartzDerivative H) ξ‖^2 := by
  rw [mul_pow,tubeFourierWeight_sq,tubeSchwartz_fourier_derivative_norm_sq]
  field_simp [hp.ne',Real.pi_ne_zero] <;> ring

theorem tubeSchwartz_fourier_sq_integrable (H:𝓢(ℝ,ℂ)) :
    Integrable (fun ξ=>‖𝓕 H ξ‖^2) := by
  exact (memLp_two_iff_integrable_sq_norm
    (𝓕 H).continuous.aestronglyMeasurable).mp ((𝓕 H).memLp 2 (by norm_num) volume)

theorem tubeFourierWeighted_L2 (H:𝓢(ℝ,ℂ)) {p:ℝ} (hp:0<p) :
    MemLp (fun ξ=>tubeFourierWeight p ξ*‖𝓕 H ξ‖) 2 volume := by
  have hc:Continuous (fun ξ=>tubeFourierWeight p ξ*‖𝓕 H ξ‖) :=
    (tubeFourierWeight_continuous p).mul (𝓕 H).continuous.norm
  apply (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
  simp_rw [tubeFourier_weighted_sq H hp]
  exact (tubeSchwartz_fourier_sq_integrable H).add
    ((tubeSchwartz_fourier_sq_integrable (tubeSchwartzDerivative H)).const_mul _)

theorem tubeFourierWeighted_sq_integral (H:𝓢(ℝ,ℂ)) {p:ℝ} (hp:0<p) :
    (∫ ξ,(tubeFourierWeight p ξ*‖𝓕 H ξ‖)^2)=
      (∫ x,‖H x‖^2)+(2*Real.pi*p)⁻¹^2*(∫ x,‖deriv H x‖^2) := by
  simp_rw [tubeFourier_weighted_sq H hp]
  rw [integral_add (tubeSchwartz_fourier_sq_integrable H)
    ((tubeSchwartz_fourier_sq_integrable (tubeSchwartzDerivative H)).const_mul _),
    integral_const_mul,SchwartzMap.integral_norm_sq_fourier,
    SchwartzMap.integral_norm_sq_fourier]
  simp only [tubeSchwartzDerivative,SchwartzMap.derivCLM_apply]

theorem tubeSchwartz_scaled_fourier_L1 (H:𝓢(ℝ,ℂ)) {p:ℝ} (hp:0<p) :
    (∫ ξ,‖𝓕 H ξ‖)≤
      Real.sqrt (Real.pi*p)*
        Real.sqrt ((∫ x,‖H x‖^2)+(2*Real.pi*p)⁻¹^2*(∫ x,‖deriv H x‖^2)) := by
  let f:=fun ξ=>(tubeFourierWeight p ξ)⁻¹
  let g:=fun ξ=>tubeFourierWeight p ξ*‖𝓕 H ξ‖
  have hf:MemLp f (ENNReal.ofReal (2:ℝ)) volume := by
    simpa [f] using tubeFourierWeight_inv_L2 hp
  have hg:MemLp g (ENNReal.ofReal (2:ℝ)) volume := by
    simpa [g] using tubeFourierWeighted_L2 H hp
  have hnF:0≤ᵐ[volume] f:=Filter.Eventually.of_forall fun ξ=>inv_nonneg.2 (tubeFourierWeight_pos p ξ).le
  have hnG:0≤ᵐ[volume] g:=Filter.Eventually.of_forall fun ξ=>mul_nonneg
    (tubeFourierWeight_pos p ξ).le (norm_nonneg _)
  have h:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hnF hnG hf hg
  have he (ξ:ℝ):f ξ*g ξ=‖𝓕 H ξ‖ := by
    unfold f g
    rw [←mul_assoc,inv_mul_cancel₀ (tubeFourierWeight_pos p ξ).ne',one_mul]
  simp_rw [he] at h
  simp only [f,g,Real.rpow_two,←Real.sqrt_eq_rpow,
    tubeFourierWeight_inv_sq_integral hp,tubeFourierWeighted_sq_integral H hp] at h
  exact h

/-- The literal scaled amplitude assertion. If the chart amplitude
and its first angular derivative have squared L² bounds C²/p and
C²p respectively, its Fourier L¹ norm is bounded independently of p.
Apply this with C=C_k p^k to each spatial/parameter derivative. -/
theorem tubeSchwartz_scaled_fourier_L1_uniform (H:𝓢(ℝ,ℂ)) {p C:ℝ}
    (hp:0<p) (hC:0≤C)
    (h0:(∫ x,‖H x‖^2)≤C^2/p)
    (h1:(∫ x,‖deriv H x‖^2)≤C^2*p) :
    (∫ ξ,‖𝓕 H ξ‖)≤C*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2)) := by
  have h:=tubeSchwartz_scaled_fourier_L1 H hp
  have hi:(∫ x,‖H x‖^2)+(2*Real.pi*p)⁻¹^2*(∫ x,‖deriv H x‖^2)≤
      C^2/p+(2*Real.pi*p)⁻¹^2*(C^2*p) :=
    add_le_add h0 (mul_le_mul_of_nonneg_left h1 (sq_nonneg _))
  calc
    _≤Real.sqrt (Real.pi*p)*Real.sqrt (C^2/p+(2*Real.pi*p)⁻¹^2*(C^2*p)) :=
      h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg _))
    _=C*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2)) := by
      rw [←Real.sqrt_mul (by positivity : 0≤Real.pi*p)]
      have he:Real.pi*p*(C^2/p+(2*Real.pi*p)⁻¹^2*(C^2*p))=
        C^2*(Real.pi*(1+(2*Real.pi)⁻¹^2)) := by
        field_simp [hp.ne',Real.pi_ne_zero] <;> ring
      rw [he,Real.sqrt_mul (sq_nonneg C),Real.sqrt_sq hC]

/-- Exact Fresnel bound at chart scale, with no dependence on the
position of the critical point relative to the Gaussian peak. -/
theorem tubeSchwartz_fresnel_uniform (H:𝓢(ℝ,ℂ)) {p C L:ℝ}
    (hp:0<p) (hC:0≤C) (hL:L≠0)
    (h0:(∫ x,‖H x‖^2)≤C^2/p)
    (h1:(∫ x,‖deriv H x‖^2)≤C^2*p) :
    ‖∫ x,H x*tubeGaussianChirp (tubeFresnelB L) x‖≤
      Real.sqrt (2*Real.pi/|L|)*(C*Real.sqrt (Real.pi*(1+(2*Real.pi)⁻¹^2))) := by
  have h:=tubeFresnel_norm_bound H H.continuous H.integrable
    (by simpa only [SchwartzMap.fourier_coe] using (𝓕 H).integrable) hL
  exact h.trans (mul_le_mul_of_nonneg_left
    (tubeSchwartz_scaled_fourier_L1_uniform H hp hC h0 h1) (Real.sqrt_nonneg _))

#print axioms tubeSchwartz_fourier_derivative
#print axioms tubeFourierWeighted_sq_integral
#print axioms tubeSchwartz_scaled_fourier_L1
#print axioms tubeSchwartz_scaled_fourier_L1_uniform
#print axioms tubeSchwartz_fresnel_uniform
end Wigner.Opposing.Tube
