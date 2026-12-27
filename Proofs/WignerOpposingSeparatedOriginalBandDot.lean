module
public import WignerOpposingSeparatedBandSlopeExtensionDot

@[expose] public section

/-! Identity with the original physical normalized scalar, Gaussian
and cutoff factors, including the temporal wave in tubeWeight rather
than duplicating it. This wrapper does not derive a new asymptotic
kernel. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set MeasureTheory SchwartzMap
open scoped SchwartzMap

def separatedOriginalPhysicalCutoffDot (b σ q z η g L : ℝ)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ)
    (p : SeparatedAmplitudeChartDot) : ℝ :=
  χz z*χg g*χroot p*
    χTube (angularT b (q*z) (η*g)-center b (q*z))*
    (1-ζ ((q*z)/σ))*
    (1-ζ ((angularT b (q*z) (η*g)-center b (q*z))/(L*σ)))

def separatedOriginalPhysicalGaussianDot (b σ q z η g n θ U V : ℝ) : ℂ :=
  let t := angularT b (q*z) (η*g)
  let s := frequency σ (q*z)
  let K := q^2/σ
  Complex.exp (-coeffA b s t*((K*U:ℝ):ℂ)-coeffB b s t*((K*V:ℝ):ℂ)+
    coeffC b s t*((K*Real.sqrt U*Real.sqrt V*Real.cos θ:ℝ):ℂ) -
      ((n*θ:ℝ):ℂ)*Complex.I)

def separatedOriginalPhysicalIntegrandDot (e L : ℝ) (j : ℕ)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ)
    (q R η n : ℝ) (f v : ℝ→ℂ) (θ g : ℝ) (w : ℝ×ℝ×ℝ) : ℂ :=
  let σ := 1/R
  let z := w.1
  let b := shearB e
  let p := separatedPhysicalEnergyPointDot q R η (σ/η) g θ w
  (separatedOriginalPhysicalCutoffDot b σ q z η g L χTube ζ χz χg χroot p:ℂ)*
    separatedPhysicalBandScalarDot e σ q z (angularT b (q*z) (η*g)) η j*
    separatedOriginalPhysicalGaussianDot b σ q z η g n θ w.2.1 w.2.2*
    (f w.2.1*v w.2.2)

theorem separatedOriginalPhysicalGaussian_phase_dot {b σ q z η g n θ U V : ℝ}
    (hb : b≠0) (_hσ : 0<σ) (hq : 0<q) (hz : 0<z)
    (hRad : 0≤1+b*(q*z)^2+2*b*(q*z)*(η*g))
    (hU : 0≤U) (hV : 0≤V) :
    separatedOriginalPhysicalGaussianDot b σ q z η g n θ U V =
      Complex.exp (separatedPhysicalResidualExponentDot b σ (q*z)
        (angularT b (q*z) (η*g)) (q^2/σ) (Real.sqrt U) (Real.sqrt V) θ)*
      Flandrin.OpposingCutoff.wave
        (separatedRootPhaseDot b (q*z) (1/σ) (q^2/σ) η (Real.sqrt U) (Real.sqrt V) θ n g-
          (q*z)/σ) := by
  unfold separatedOriginalPhysicalGaussianDot separatedPhysicalResidualExponentDot
    Flandrin.OpposingCutoff.wave
  rw [←Complex.exp_add,separatedRootPhase_coefficients_dot hb (mul_ne_zero hq.ne' hz.ne') hRad,
    Real.sq_sqrt hU,Real.sq_sqrt hV,separated_gamma_angularT_dot hb (mul_ne_zero hq.ne' hz.ne') hRad]
  push_cast
  ring

/-- The exact physical coefficient (including the original Jacobian
and tubeWeight) and the normalized pairing agree on the finite
retained band. This is also equality outside the compact shell:
the root cutoff is zero there, so nothing is extended by assumption. -/
theorem separatedOriginalPhysicalIntegrand_eq_dot
    {e L M z₀ g₀ E ρ q R η n θ g : ℝ} (j : ℕ)
    (hL : 0<L) (hz₀ : 0<z₀) (hg₀ : 0<g₀) (hq : 0<q) (hR : 0<R) (hη : 0<η)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ)
    (hχSupp : ∀ p∉separatedCompactChartDot M (shearB e) z₀ g₀ E ρ,χroot p=0)
    {B H : SeparatedAmplitudeChartDot→ℂ}
    (hBEq : ∀ p,B p=separatedLiteralAmplitudeCoefficientDot e L j χTube ζ χz χg χroot p)
    (hHEq : ∀ p∈separatedCompactChartDot M (shearB e) z₀ g₀ E ρ,
      H p=separatedResidualChartDot (shearB e) p)
    (high : Bool) (hInter : high=false → q=1)
    (f v : 𝓢(ℝ,ℂ)) (w : ℝ×ℝ×ℝ) (hz : 0<w.1) (hU : 0≤w.2.1) (hV : 0≤w.2.2)
    (hRad : 0<1+shearB e*(q*w.1)^2+2*shearB e*(q*w.1)*(η*g)) :
    separatedOriginalPhysicalIntegrandDot e L j χTube ζ χz χg χroot q R η n f v θ g w =
      ((((R*q)*separatedBandWeightDot high q j:ℝ):ℂ))*
        separatedPhysicalEnergyIntegrandDot B H (shearB e) q R η ((1/R)/η) n f v θ g w := by
  let b := shearB e
  let σ := 1/R
  let z := w.1
  let p := separatedPhysicalEnergyPointDot q R η (σ/η) g θ w
  let K := separatedCompactChartDot M b z₀ g₀ E ρ
  have hb : 1≤b := by unfold b shearB; nlinarith [sq_nonneg e]
  have hb0 := zero_lt_one.trans_le hb
  have hσ : 0<σ := by unfold σ; positivity
  change (↑(separatedOriginalPhysicalCutoffDot b σ q z η g L χTube ζ χz χg χroot p):ℂ)*
    separatedPhysicalBandScalarDot e σ q z (angularT b (q*z) (η*g)) η j*
    separatedOriginalPhysicalGaussianDot b σ q z η g n θ w.2.1 w.2.2*
    (f w.2.1*v w.2.2) =
      (↑((R*q)*separatedBandWeightDot high q j):ℂ)*
        (B p*Complex.exp (((q^2:ℝ):ℂ)*H p)*
          Flandrin.OpposingCutoff.wave (separatedPhysicalEnergyPhaseDot b q R η n θ g w)*
          (f w.2.1*v w.2.2))
  by_cases hp : p∈K
  · have hS := separatedChartGuard_scalar_dot hz₀ hg₀ hp.2
    have hP : σ/q=1/(R*q) := by unfold σ; field_simp [hR.ne',hq.ne']
    have hν : σ*q=q/R := by unfold σ; ring
    have hDen : separatedNormalizedDenDot e (1/q) (σ/q) z (η*g)≠0 := by
      rw [hP]; exact hS.2.2.1
    have hFreq : frequency (σ/q) z≠0 := by rw [hP]; exact hS.2.2.2.1
    have hDet : separatedDetuningDenDot (σ/q) (σ/η) z g≠0 := by rw [hP]; exact hS.2.2.2.2
    have hCut := separatedNormalizedCutoffs_actual_dot hb0 hσ hq hz hη hL hRad p
      (by rfl) hP.symm (by rfl) (by rfl) (by rfl) (by rfl) χTube ζ χz χg χroot
    have hRes := separatedResidualChart_actual_dot hb0 hσ hq hz hRad p
      (by rfl) hP.symm (by rfl) (by rfl) (by rfl) hν.symm
    have hPref := separatedHigh_prefactor_exact_dot hσ hq hz hη hRad hFreq hDet hDen j
    have hPR : (q/σ)*(q^((j:ℝ)/2)/q^2)=(R*q)*separatedBandWeightDot high q j := by
      rw [separatedHigh_P_eq_dot hq]
      have hR' : q/σ=R*q := by unfold σ; field_simp [hR.ne']
      rw [hR']
      cases high
      · rw [hInter rfl]; simp [separatedBandWeightDot]
      · rw [show (-2:ℝ)+(j:ℝ)/2=(j:ℝ)/2-2 by ring]
        rfl
    have hG := separatedOriginalPhysicalGaussian_phase_dot hb0.ne' hσ hq hz hRad.le hU hV
      (n:=n) (θ:=θ)
    change separatedPhysicalResidualExponentDot b σ (q*z) (angularT b (q*z) (η*g))
      (q^2/σ) (Real.sqrt w.2.1) (Real.sqrt w.2.2) θ =
        ((q^2:ℝ):ℂ)*separatedResidualChartDot b p at hRes
    rw [hBEq p,hHEq p hp,hG,hRes,hPref,hPR]
    have hCeq : separatedOriginalPhysicalCutoffDot b σ q z η g L χTube ζ χz χg χroot p =
        separatedNormalizedCutoffsDot b L χTube ζ χz χg χroot p := hCut.symm
    have hScalar : separatedScalarChartDot e j p =
        separatedNormalizedBandScalarDot e (1/q) (σ/q) σ (σ/η) z η g j := by
      unfold separatedScalarChartDot
      change separatedNormalizedBandScalarDot e (1/q) (1/(R*q)) σ (σ/η) z η g j = _
      rw [←hP]
    unfold separatedLiteralAmplitudeCoefficientDot
    rw [hCeq,hScalar]
    have hR' : 1/σ=R := by unfold σ; field_simp [hR.ne']
    have hK' : q^2/σ=R*q^2 := by
      rw [div_eq_mul_inv,←one_div,hR',mul_comm]
    have hW : Complex.exp ((((q*z/σ:ℝ):ℂ))*Complex.I)*
        Flandrin.OpposingCutoff.wave (separatedRootPhaseDot b (q*z) (1/σ) (q^2/σ) η
          (Real.sqrt w.2.1) (Real.sqrt w.2.2) θ n g-(q*z)/σ) =
        Flandrin.OpposingCutoff.wave (separatedPhysicalEnergyPhaseDot b q R η n θ g w) := by
      unfold Flandrin.OpposingCutoff.wave separatedPhysicalEnergyPhaseDot
      rw [←Complex.exp_add,hR',hK']
      congr 1
      push_cast
      ring
    rw [←hW]
    dsimp only [z,b]
    ring
  · have h0 := hχSupp p hp
    have hB0 : B p=0 := by
      rw [hBEq p]
      simp [separatedLiteralAmplitudeCoefficientDot,separatedNormalizedCutoffsDot,h0]
    unfold separatedOriginalPhysicalCutoffDot
    rw [h0,hB0]
    simp

/-- The original scalar/root-energy kernel integrated in exactly
the changed variables, with no extra phase or scale. The universal
angular normalization is applied by the caller's angular-mode
decomposition. -/
def separatedOriginalPhysicalBandPairDot (e L : ℝ) (j : ℕ)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ)
    (q R η n G l u W : ℝ) (f v : ℝ→ℂ) : ℂ :=
  ∫ θ in Icc (0:ℝ) (2*Real.pi), ∫ g in Ioc (-G) G,
    ∫ w,separatedOriginalPhysicalIntegrandDot e L j χTube ζ χz χg χroot q R η n f v θ g w
      ∂separatedFiniteEnergyMeasureDot l u W

theorem separatedOriginalPhysicalBandPair_eq_dot
    {e L M z₀ g₀ E ρ q R η n G l u W : ℝ} (j : ℕ)
    (hL : 0<L) (hz₀ : 0<z₀) (hg₀ : 0<g₀) (hq : 0<q) (hR : 0<R) (hη : 0<η)
    (hl : 0<l)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ)
    (hχSupp : ∀ p∉separatedCompactChartDot M (shearB e) z₀ g₀ E ρ,χroot p=0)
    {B H : SeparatedAmplitudeChartDot→ℂ}
    (hBEq : ∀ p,B p=separatedLiteralAmplitudeCoefficientDot e L j χTube ζ χz χg χroot p)
    (hHEq : ∀ p∈separatedCompactChartDot M (shearB e) z₀ g₀ E ρ,
      H p=separatedResidualChartDot (shearB e) p)
    (high : Bool) (hInter : high=false → q=1)
    (hRad : ∀ g∈Icc (-G) G,∀ z∈Icc l u,
      0<1+shearB e*(q*z)^2+2*shearB e*(q*z)*(η*g))
    (f v : 𝓢(ℝ,ℂ)) :
    separatedOriginalPhysicalBandPairDot e L j χTube ζ χz χg χroot q R η n G l u W f v =
      separatedPhysicalBandPairDot B H high (shearB e) q R η ((1/R)/η) n G l u W j f v := by
  unfold separatedOriginalPhysicalBandPairDot separatedPhysicalBandPairDot
  simp only [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with θ hθ
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with g hg
  apply integral_congr_ae
  filter_upwards [separatedFiniteEnergyBox_ae_dot l u W] with w hw
  exact separatedOriginalPhysicalIntegrand_eq_dot j hL hz₀ hg₀ hq hR hη χTube ζ χz χg χroot hχSupp
    hBEq hHEq high hInter f v w (hl.trans_le hw.1.1) hw.2.1.1 hw.2.2.1
    (hRad g (Ioc_subset_Icc_self hg) w.1 hw.1)

#print axioms separatedOriginalPhysicalGaussian_phase_dot
#print axioms separatedOriginalPhysicalIntegrand_eq_dot
#print axioms separatedOriginalPhysicalBandPair_eq_dot

end Wigner.Opposing.Tube
