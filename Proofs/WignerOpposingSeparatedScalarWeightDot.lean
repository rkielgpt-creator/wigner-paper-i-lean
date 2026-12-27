module
public import WignerOpposingSeparatedGPhaseDot
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section

/-! All scalar physical weights in the separated intermediate/high
band, factoring only the manuscript lambda P and temporal wave.
The spectator Δ power remains the same branch, with positive q used
for its exact scaling. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set

def separatedNormalizedDeltaDot (b r σ z γ : ℝ) : ℂ :=
  ((r*(2+(1+b)*σ+b*σ^2)+2*b*z*γ:ℝ):ℂ)+
    ((z*(1+b+2*b*σ):ℝ):ℂ)*Complex.I

def separatedNormalizedDenDot (e r a z γ : ℝ) : ℂ :=
  (e:ℂ)^2*(frequency a z)^2+
    ((4*(r^2+shearB e*z^2+2*shearB e*r*z*γ):ℝ):ℂ)

def separatedDetuningDenDot (a k z g : ℝ) : ℂ :=
  ((a*k+2*z*g:ℝ):ℂ)+((2*z*k:ℝ):ℂ)*Complex.I

/-- Literal C coefficient in the gamma chart. -/
theorem separated_coeffC_detuning_dot {b σ τ t : ℝ} (hb : b ≠ 0)
    (hτ : τ ≠ 0) (hs : frequency σ τ ≠ 0) :
    coeffC b (frequency σ τ) t =
      -((σ:ℂ)^2+2*(σ:ℂ)*(τ:ℂ)*Complex.I+
        2*(τ:ℂ)*(gamma b τ t:ℂ))/(2*frequency σ τ) := by
  have ht := gamma_identity (t:=t) hb hτ
  have hu : uMinus t*uPlus t = -b*τ^2-2*b*τ*gamma b τ t := by
    unfold uMinus uPlus
    nlinarith only [ht]
  rw [coeffC_formula]
  have he : ((uMinus t:ℝ):ℂ)*((uPlus t:ℝ):ℂ) =
      ((-b*τ^2-2*b*τ*gamma b τ t:ℝ):ℂ) := by exact_mod_cast hu
  rw [he]
  push_cast
  field_simp [hb,hs]
  unfold frequency
  ring_nf; simp only [Complex.I_sq]; ring

theorem separatedFrequency_scale_dot {σ q z : ℝ} (hq : q ≠ 0) :
    frequency σ (q*z)=(q:ℂ)*frequency (σ/q) z := by
  unfold frequency
  push_cast
  field_simp [hq]

theorem separatedNormalizedDelta_exact_dot {b σ q z t : ℝ} (hb : b ≠ 0)
    (hq : q ≠ 0) (hz : z ≠ 0) :
    delta b (frequency σ (q*z)) t =
      (q:ℂ)*separatedNormalizedDeltaDot b (1/q) σ z (gamma b (q*z) t) := by
  have ht := gamma_identity (t:=t) hb (mul_ne_zero hq hz)
  apply Complex.ext
  · rw [delta_re]
    simp only [separatedNormalizedDeltaDot,Complex.mul_re,Complex.add_re,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,sub_zero,add_zero]
    field_simp [hq]; nlinarith only [ht]
  · rw [delta_im]
    simp only [separatedNormalizedDeltaDot,Complex.mul_im,Complex.add_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      mul_zero,zero_mul,add_zero,zero_add,mul_one]
    ring

theorem separatedNormalizedDen_exact_dot {e σ q z t : ℝ}
    (hq : q ≠ 0) (hz : z ≠ 0) :
    denominator e (frequency σ (q*z)) t =
      (q:ℂ)^2*separatedNormalizedDenDot e (1/q) (σ/q) z (gamma (shearB e) (q*z) t) := by
  have hb : 0 < shearB e := by unfold shearB; positivity
  have ht := gamma_identity (t:=t) hb.ne' (mul_ne_zero hq hz)
  have ht' : t^2 = q^2*(4*((1/q)^2+shearB e*z^2+
      2*shearB e*(1/q)*z*gamma (shearB e) (q*z) t)) := by
    field_simp [hq]
    nlinarith only [ht]
  unfold denominator separatedNormalizedDenDot
  rw [separatedFrequency_scale_dot hq]
  have he := congrArg Complex.ofReal ht'
  push_cast at he
  rw [he]
  push_cast
  ring

theorem separatedDetuningRatio_exact_dot {b σ q z t η g : ℝ}
    (hb : b ≠ 0) (hq : q ≠ 0) (hz : z ≠ 0) (hη : η ≠ 0)
    (hγ : gamma b (q*z) t=η*g)
    (hs : frequency σ (q*z) ≠ 0)
    (hsh : frequency (σ/q) z ≠ 0)
    (hD : separatedDetuningDenDot (σ/q) (σ/η) z g ≠ 0) :
    (η:ℂ)/coeffC b (frequency σ (q*z)) t =
      -2*frequency (σ/q) z/separatedDetuningDenDot (σ/q) (σ/η) z g := by
  rw [separated_coeffC_detuning_dot hb (mul_ne_zero hq hz) hs,hγ,
    separatedFrequency_scale_dot hq]
  have hnum :
      (σ:ℂ)^2+2*(σ:ℂ)*((q*z:ℝ):ℂ)*Complex.I+
        2*((q*z:ℝ):ℂ)*((η*g:ℝ):ℂ) =
      (q:ℂ)*(η:ℂ)*separatedDetuningDenDot (σ/q) (σ/η) z g := by
    unfold separatedDetuningDenDot
    push_cast
    field_simp [hq,hη]; ring
  rw [hnum]
  field_simp [hq,hη,hsh,hD]

theorem separatedNormalizedDelta_slit_dot {b r σ z γ : ℝ}
    (hb : 1 ≤ b) (hσ : 0 ≤ σ) (hz : 0 < z) :
    separatedNormalizedDeltaDot b r σ z γ ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  have hb' : 0 ≤ b := by linarith
  have h : 0 < z*(1+b+2*b*σ) := by positivity
  have him : (separatedNormalizedDeltaDot b r σ z γ).im=z*(1+b+2*b*σ) := by
    simp only [separatedNormalizedDeltaDot,Complex.add_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,zero_add,add_zero]
  rw [him]
  exact h.ne'

/-- Open analytic extension through the physical zero inverse scale.
The imaginary part remains strictly positive for σ≥-1/4. Physical
substitutions still always have σ>0. -/
theorem separatedNormalizedDelta_slit_extended_dot {b r σ z γ : ℝ}
    (hb : 1≤b) (hσ : -(1/4:ℝ)≤σ) (hz : 0<z) :
    separatedNormalizedDeltaDot b r σ z γ ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  right
  have hh := mul_le_mul_of_nonneg_left hσ (show 0≤2*b by linarith)
  have h0 : 0<1+b+2*b*σ := by nlinarith
  have h := mul_pos hz h0
  have him : (separatedNormalizedDeltaDot b r σ z γ).im=z*(1+b+2*b*σ) := by
    simp only [separatedNormalizedDeltaDot,Complex.add_im,Complex.ofReal_im,
      Complex.mul_im,Complex.ofReal_re,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,zero_add,add_zero]
  rw [him]
  exact h.ne'

theorem separatedNormalizedDen_real_lower_dot {e r a z γ : ℝ}
    (hz : 0 < z) (hγ : |r*γ| ≤ z/(4*shearB e)) :
    2*z^2 ≤ (separatedNormalizedDenDot e r a z γ).re := by
  have hb : 0 < shearB e := by unfold shearB; positivity
  have hl := (abs_le.mp hγ).1
  have h := mul_le_mul_of_nonneg_left hl (show 0 ≤ 8*shearB e*z by positivity)
  have hh : -(z/(4*shearB e))*(8*shearB e*z) = -2*z^2 := by
    field_simp [hb.ne']; ring
  rw [mul_comm (8*shearB e*z),hh] at h
  unfold separatedNormalizedDenDot frequency
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
    mul_zero,zero_mul,sub_zero,add_zero,zero_add,mul_one]
  have he : e^2=4*(shearB e-1) := by unfold shearB; ring
  have he' := congrArg (fun v : ℝ => v*z^2) he
  nlinarith only [h,he',mul_nonneg (sq_nonneg e) (sq_nonneg a),sq_nonneg r]

theorem separatedDetuningDen_norm_lower_dot {a k z g g₀ : ℝ}
    (hz : 0 < z) (_hg₀ : 0 < g₀) (hg : g₀ ≤ |g|)
    (hsmall : |a*k| ≤ z*g₀) :
    z*g₀ ≤ ‖separatedDetuningDenDot a k z g‖ := by
  have h : |2*z*g| ≤ |a*k+2*z*g|+|a*k| := by
    calc
      _ = |a*k+2*z*g + -(a*k)| := by congr 1; ring
      _ ≤ _ := by simpa only [abs_neg] using abs_add_le (a*k+2*z*g) (-(a*k))
  have hg' : 2*z*g₀ ≤ |2*z*g| := by
    rw [abs_mul,abs_of_pos (by positivity : 0 < 2*z)]
    exact mul_le_mul_of_nonneg_left hg (by positivity)
  have hRe : |a*k+2*z*g| ≤ ‖separatedDetuningDenDot a k z g‖ := by
    simpa [separatedDetuningDenDot,Complex.add_re,Complex.mul_re] using
      Complex.abs_re_le_norm (separatedDetuningDenDot a k z g)
  linarith

theorem separatedHigh_t_jacobian_dot {b q z γ : ℝ} (hb : 0 < b)
    (hq : 0 < q) (hz : 0 < z) (hRad : 0 < 1+b*(q*z)^2+2*b*(q*z)*γ) :
    4*b*(q*z)/angularT b (q*z) γ =
      2*b*z/highRoot b ((1/q,γ),z) := by
  have hR : highRad b ((1/q,γ),z)=(1+b*(q*z)^2+2*b*(q*z)*γ)/q^2 := by
    unfold highRad
    field_simp [hq.ne']; ring
  have h0 : 0 < highRoot b ((1/q,γ),z) := by
    unfold highRoot
    rw [hR]
    positivity
  have ht : angularT b (q*z) γ=2*q*highRoot b ((1/q,γ),z) := by
    unfold angularT highRoot
    rw [hR,Real.sqrt_div hRad.le,
      Real.sqrt_sq hq.le]
    field_simp [hq.ne']
  rw [ht]
  field_simp [hq.ne',h0.ne']; ring

/-- Exact normalized positive-q spectator branch. -/
theorem separatedNormalizedDelta_cpow_dot {b σ q z t : ℝ} {j : ℕ}
    (hb : b ≠ 0) (hq : 0 < q) (hz : z ≠ 0) :
    (delta b (frequency σ (q*z)) t)^((j:ℂ)/2) =
      ((q^((j:ℝ)/2):ℝ):ℂ)*
        (separatedNormalizedDeltaDot b (1/q) σ z (gamma b (q*z) t))^((j:ℂ)/2) := by
  rw [separatedNormalizedDelta_exact_dot hb hq.ne' hz,
    Complex.ofReal_mul_cpow hq.le]
  rw [Complex.ofReal_cpow hq.le]
  push_cast; rfl

def separatedPhysicalBandScalarDot (e σ q z t η : ℝ) (j : ℕ) : ℂ :=
  ((q^2/σ:ℝ):ℂ)*(q:ℂ)*((4*shearB e*(q*z)/t:ℝ):ℂ)*
    ((η:ℂ)/coeffC (shearB e) (frequency σ (q*z)) t)*
    ((4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency σ (q*z))^2)⁻¹*
    tubeWeight e σ (q*z) t (1/σ) j

def separatedNormalizedBandScalarDot (e r a σ k z η g : ℝ) (j : ℕ) : ℂ :=
  (e:ℂ)*Complex.exp 1*
    (separatedNormalizedDeltaDot (shearB e) r σ z (η*g))^((j:ℂ)/2)/
    ((Real.pi:ℂ)*separatedNormalizedDenDot e r a z (η*g))*
    ((4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency a z)^2)⁻¹*
    (-2*frequency a z/separatedDetuningDenDot a k z g)*
    ((2*shearB e*z/highRoot (shearB e) ((r,η*g),z):ℝ):ℂ)

theorem separatedHigh_gaussianPrefactor_dot (e σ q z : ℝ) :
    ((4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency σ (q*z))^2)⁻¹ =
      (4*(Real.pi:ℂ)*(shearB e:ℂ)*frequency σ (q*z))^(-2:ℤ) := by
  norm_num [zpow_neg]

theorem separatedTime_wave_factor_dot {σ τ : ℝ} (hσ : σ ≠ 0) :
    Complex.exp (frequency σ τ*((1/σ:ℝ):ℂ)) =
      Complex.exp 1*Complex.exp ((((τ/σ:ℝ):ℂ))*Complex.I) := by
  rw [←Complex.exp_add]
  congr 1
  unfold frequency
  push_cast
  field_simp [hσ]

/-- The exact physical high prefactor = lambda P times the normalized
bounded-chart scalar and temporal wave. Here R=1/sigma, lambda=qR,
P=q^(j/2)/q². The same identity at q=1 is the intermediate branch. -/
theorem separatedHigh_prefactor_exact_dot {e σ q z η g : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) (hz : 0 < z) (hη : 0 < η)
    (hRad : 0 < 1+shearB e*(q*z)^2+2*shearB e*(q*z)*(η*g))
    (hS : frequency (σ/q) z ≠ 0)
    (hDet : separatedDetuningDenDot (σ/q) (σ/η) z g ≠ 0)
    (hDen : separatedNormalizedDenDot e (1/q) (σ/q) z (η*g) ≠ 0)
    (j : ℕ) :
    separatedPhysicalBandScalarDot e σ q z (angularT (shearB e) (q*z) (η*g)) η j =
      ((((q/σ)*(q^((j:ℝ)/2)/q^2):ℝ):ℂ))*
      Complex.exp ((((q*z/σ:ℝ):ℂ))*Complex.I)*
      separatedNormalizedBandScalarDot e (1/q) (σ/q) σ (σ/η) z η g j := by
  let b := shearB e
  let t := angularT b (q*z) (η*g)
  have hb : 0 < b := by unfold b shearB; positivity
  have hs : frequency σ (q*z) ≠ 0 := by
    rw [separatedFrequency_scale_dot hq.ne']
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hq.ne') hS
  have hg : gamma b (q*z) t=η*g :=
    separated_gamma_angularT_dot hb.ne' (mul_ne_zero hq.ne' hz.ne') hRad.le
  have hJ := separatedHigh_t_jacobian_dot hb hq hz hRad
  have hD := separatedNormalizedDen_exact_dot (e:=e) (σ:=σ) (t:=t) hq.ne' hz.ne'
  change _ = (q:ℂ)^2*separatedNormalizedDenDot e (1/q) (σ/q) z (gamma b (q*z) t) at hD
  rw [hg] at hD
  have hδ := separatedNormalizedDelta_cpow_dot (σ:=σ) (j:=j) (t:=t)
    hb.ne' hq hz.ne'
  rw [hg] at hδ
  have hC := separatedDetuningRatio_exact_dot hb.ne' hq.ne' hz.ne' hη.ne' hg hs hS hDet
  change separatedPhysicalBandScalarDot e σ q z t η j = _
  unfold separatedPhysicalBandScalarDot separatedNormalizedBandScalarDot tubeWeight

  rw [hJ,hD,hδ,hC,separatedTime_wave_factor_dot hσ.ne',separatedFrequency_scale_dot hq.ne']
  push_cast
  dsimp only [b]
  have hb' : shearB e≠0 := hb.ne'
  field_simp [hσ.ne',hq.ne',Real.pi_ne_zero,hb',hS,hDet,hDen]

theorem separatedHigh_P_eq_dot {q : ℝ} (hq : 0 < q) (j : ℕ) :
    q^((j:ℝ)/2)/q^2=q^(-2+(j:ℝ)/2) := by
  rw [show (-2:ℝ)+(j:ℝ)/2=(j:ℝ)/2-2 by ring,Real.rpow_sub hq]
  simp

#print axioms separated_coeffC_detuning_dot
#print axioms separatedFrequency_scale_dot
#print axioms separatedNormalizedDelta_exact_dot
#print axioms separatedNormalizedDen_exact_dot
#print axioms separatedDetuningRatio_exact_dot
#print axioms separatedNormalizedDelta_slit_dot
#print axioms separatedNormalizedDelta_slit_extended_dot
#print axioms separatedNormalizedDen_real_lower_dot
#print axioms separatedDetuningDen_norm_lower_dot
#print axioms separatedHigh_t_jacobian_dot
#print axioms separatedNormalizedDelta_cpow_dot
#print axioms separatedHigh_gaussianPrefactor_dot
#print axioms separatedTime_wave_factor_dot
#print axioms separatedHigh_prefactor_exact_dot
#print axioms separatedHigh_P_eq_dot

end Wigner.Opposing.Tube
