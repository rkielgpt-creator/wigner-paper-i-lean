module
public import WignerOpposingSeparatedScalarSmoothDot
public import WignerOpposingSeparatedResidualDot

@[expose] public section

/-! Smoothness of the actual complex residual on the high normalized
chart, and exact inner-cutoff arguments. No assumed bound of the
already integrated oscillatory expression. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set
open scoped ContDiff

def separatedResidualChartDot (b : ℝ) (p : SeparatedAmplitudeChartDot) : ℂ :=
  separatedHighResidualExponentDot b (p 1) (p 7) (separatedBandPointDot p)
    (p 8) (p 9) (p 10)

def separatedResidualDomainDot (b : ℝ) : Set SeparatedAmplitudeChartDot :=
  separatedBandPointDot ⁻¹' normalizedDomain b

theorem separatedResidualDomain_open_dot (b : ℝ) :
    IsOpen (separatedResidualDomainDot b) :=
  (normalizedDomain_open b).preimage separatedBandPoint_smooth_dot.continuous

theorem separatedResidualChart_smoothOn_dot {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ ∞ (separatedResidualChartDot b) (separatedResidualDomainDot b) := by
  let U := separatedResidualDomainDot b
  let P := separatedBandPointDot
  let D (p : SeparatedAmplitudeChartDot) := scaledDen (p 1) (P p)
  let M (p : SeparatedAmplitudeChartDot) := highMinusRatio b (P p)
  let N (p : SeparatedAmplitudeChartDot) := highPlusRatio b (P p)
  have hP : ContDiff ℝ ∞ P := separatedBandPoint_smooth_dot
  have hM : ContDiffOn ℝ ∞ M U :=
    (highMinusRatio_smooth b).comp hP.contDiffOn (fun _ hp => hp)
  have hN : ContDiffOn ℝ ∞ N U :=
    (highPlusRatio_smooth b).comp hP.contDiffOn (fun _ hp => hp)
  have hD : ContDiff ℝ ∞ D := by unfold D P scaledDen separatedBandPointDot; fun_prop
  have hd (p : SeparatedAmplitudeChartDot) (hp : p∈U) : 0 < D p := by
    have hz : 0 < (P p).2 := (show P p∈normalizedDomain b from hp).1
    unfold D scaledDen
    positivity
  have hA : ContDiffOn ℝ ∞ (fun p => separatedHighAReDot b (p 1) (P p)) U := by
    unfold separatedHighAReDot
    exact contDiffOn_const.add ((hM.pow 2).div
      (contDiffOn_const.mul hD.contDiffOn) (fun p hp => by
        exact mul_ne_zero (by positivity : (4*b)≠0) (hd p hp).ne'))
  have hB : ContDiffOn ℝ ∞ (fun p => separatedHighBReDot b (p 1) (P p)) U := by
    unfold separatedHighBReDot
    exact contDiffOn_const.add ((hN.pow 2).div
      (contDiffOn_const.mul hD.contDiffOn) (fun p hp => by
        exact mul_ne_zero (by positivity : (4*b)≠0) (hd p hp).ne'))
  have hC : ContDiffOn ℝ ∞ (fun p => separatedHighCReDot b (p 1) (P p)) U := by
    unfold separatedHighCReDot
    exact contDiffOn_const.add ((hM.mul hN).div
      (contDiffOn_const.mul hD.contDiffOn) (fun p hp => by
        exact mul_ne_zero (by positivity : (2*b)≠0) (hd p hp).ne'))
  let Q (p : SeparatedAmplitudeChartDot) : HighResidualPoint := ((p 1,p 7),P p)
  have hQ : ContDiff ℝ ∞ Q := by
    have hq : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => (p 1,p 7)) := by fun_prop
    exact hq.prodMk hP
  have hi (i : HighImagPart) : ContDiffOn ℝ ∞ (fun p => highImagCoeff b i (Q p)) U :=
    (highImagCoeff_smooth hb i).comp hQ.contDiffOn (fun _ hp => hp)
  have hiA : ContDiffOn ℝ ∞ (fun p => highAIm b (p 1) (p 7) (P p)) U := hi .A
  have hiB : ContDiffOn ℝ ∞ (fun p => highBIm b (p 1) (p 7) (P p)) U := hi .B
  have hiC : ContDiffOn ℝ ∞ (fun p => highCIm b (p 1) (p 7) (P p)) U := hi .C
  have hR : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => (P p).1.1^2) := by
    unfold P separatedBandPointDot; fun_prop
  have h_cast {f : SeparatedAmplitudeChartDot → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
      ContDiffOn ℝ ∞ (fun p => (f p:ℂ)) U := Complex.ofRealCLM.contDiff.comp_contDiffOn hf
  have hCA : ContDiffOn ℝ ∞ (fun p => separatedHighResidualADot b (p 1) (p 7) (P p)) U :=
    (h_cast hA).add ((h_cast (hR.contDiffOn.mul hiA)).mul contDiffOn_const)
  have hCB : ContDiffOn ℝ ∞ (fun p => separatedHighResidualBDot b (p 1) (p 7) (P p)) U :=
    (h_cast hB).add ((h_cast (hR.contDiffOn.mul hiB)).mul contDiffOn_const)
  have hCC : ContDiffOn ℝ ∞ (fun p => separatedHighResidualCDot b (p 1) (p 7) (P p)) U :=
    (h_cast hC).add ((h_cast (hR.contDiffOn.mul hiC)).mul contDiffOn_const)
  have hX : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => ((p 8)^2:ℝ)) := by fun_prop
  have hY : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => ((p 9)^2:ℝ)) := by fun_prop
  have hXY : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot =>
      p 8*p 9*Real.cos (p 10)) := by fun_prop
  exact ((hCA.neg.mul (h_cast hX.contDiffOn)).sub
    (hCB.mul (h_cast hY.contDiffOn))).add (hCC.mul (h_cast hXY.contDiffOn))

/-- The full physical residual exponent is exactly Q H in this chart,
where Q=q² (q=1 includes intermediate). -/
theorem separatedResidualChart_actual_dot {b σ q z η g : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hq : 0 < q) (hz : 0 < z)
    (hRad : 0 < 1+b*(q*z)^2+2*b*(q*z)*(η*g))
    (p : SeparatedAmplitudeChartDot)
    (h0 : p 0=1/q) (h1 : p 1=σ/q) (h4 : p 4=z)
    (h5 : p 5=η) (h6 : p 6=g) (h7 : p 7=σ*q) :
    separatedPhysicalResidualExponentDot b σ (q*z) (angularT b (q*z) (η*g))
      (q^2/σ) (p 8) (p 9) (p 10) =
        ((q^2:ℝ):ℂ)*separatedResidualChartDot b p := by
  have ht : 0 < angularT b (q*z) (η*g) := by unfold angularT; positivity
  have hg := separated_gamma_angularT_dot hb.ne' (mul_ne_zero hq.ne' hz.ne') hRad.le
  rw [separatedHigh_residual_exponent_exact_dot hb hσ hq hz ht,hg]
  unfold separatedResidualChartDot separatedBandPointDot
  rw [h0,h1,h4,h5,h6,h7]

/-- Exact d0/eta from detuning chart: d0=t−T0. Same variable in the
outer tube cutoff and inner ζ(d0/(Lσ)) cutoff, including high q. -/
def separatedDetuningFactorDot (b : ℝ) (p : SeparatedAmplitudeChartDot) : ℝ :=
  4*b*p 4*p 6/(highRoot b (separatedBandPointDot p)+
    Real.sqrt ((p 0)^2+b*(p 4)^2))

theorem separatedDetuningFactor_smoothOn_dot {b : ℝ} (hb : 0 < b) :
    ContDiffOn ℝ ∞ (separatedDetuningFactorDot b) (separatedResidualDomainDot b) := by
  let U := separatedResidualDomainDot b
  have hroot : ContDiffOn ℝ ∞ (fun p : SeparatedAmplitudeChartDot =>
      highRoot b (separatedBandPointDot p)) U :=
    (highRoot_smooth b).comp separatedBandPoint_smooth_dot.contDiffOn (fun _ hp => hp)
  have hR : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot =>
      (p 0)^2+b*(p 4)^2) := by fun_prop
  have hz (p : SeparatedAmplitudeChartDot) (hp : p∈U) : 0 < p 4 :=
    (show separatedBandPointDot p∈normalizedDomain b from hp).1
  have hr : ContDiffOn ℝ ∞ (fun p : SeparatedAmplitudeChartDot =>
      Real.sqrt ((p 0)^2+b*(p 4)^2)) U :=
    hR.contDiffOn.sqrt (fun p hp => by have := hz p hp; positivity)
  have hnum : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => 4*b*p 4*p 6) := by fun_prop
  unfold separatedDetuningFactorDot
  exact hnum.contDiffOn.div (hroot.add hr) (fun p hp => by
    have h1 : 0 < highRoot b (separatedBandPointDot p) :=
      Real.sqrt_pos.mpr ((show separatedBandPointDot p∈normalizedDomain b from hp).2.2.2.1)
    exact ne_of_gt (add_pos_of_pos_of_nonneg h1 (Real.sqrt_nonneg _)))

theorem separatedDetuningFactor_nonzero_dot {b : ℝ} (hb : 0 < b)
    (p : SeparatedAmplitudeChartDot) (hp : p ∈ separatedResidualDomainDot b) (hg : p 6≠0) :
    separatedDetuningFactorDot b p ≠ 0 := by
  have hz : 0 < p 4 := (show separatedBandPointDot p∈normalizedDomain b from hp).1
  have hR : 0 < highRoot b (separatedBandPointDot p) :=
    Real.sqrt_pos.mpr ((show separatedBandPointDot p∈normalizedDomain b from hp).2.2.2.1)
  unfold separatedDetuningFactorDot
  exact div_ne_zero (mul_ne_zero (by positivity : 4*b*p 4≠0) hg)
    (ne_of_gt (add_pos_of_pos_of_nonneg hR (Real.sqrt_nonneg _)))

theorem separatedDetuningFactor_actual_dot {b q z η g : ℝ} (hb : 0 < b)
    (hq : 0 < q) (hz : 0 < z)
    (hRad : 0 < 1+b*(q*z)^2+2*b*(q*z)*(η*g))
    (p : SeparatedAmplitudeChartDot) (h0 : p 0=1/q) (h4 : p 4=z)
    (h5 : p 5=η) (h6 : p 6=g) :
    angularT b (q*z) (η*g)-center b (q*z) = η*separatedDetuningFactorDot b p := by
  let T := angularT b (q*z) (η*g)
  let T₀ := center b (q*z)
  have ht : 0 < T := by unfold T angularT; positivity
  have ht₀ : 0 < T₀ := by unfold T₀ center; positivity
  have hR : highRad b (separatedBandPointDot p) =
      (1+b*(q*z)^2+2*b*(q*z)*(η*g))/q^2 := by
    unfold highRad separatedBandPointDot
    rw [h0,h4,h5,h6]
    field_simp [hq.ne']; ring
  have hT : T=2*q*highRoot b (separatedBandPointDot p) := by
    unfold T angularT highRoot
    rw [hR,Real.sqrt_div hRad.le,Real.sqrt_sq hq.le]
    field_simp [hq.ne']
  have hT₀ : T₀=2*q*Real.sqrt ((p 0)^2+b*(p 4)^2) := by
    unfold T₀ center
    rw [h0,h4]
    rw [show (1/q)^2+b*z^2=(1+b*(q*z)^2)/q^2 by
      field_simp [hq.ne'],Real.sqrt_div (by positivity),Real.sqrt_sq hq.le]
    field_simp [hq.ne']
  have hsq : T^2-T₀^2=8*b*(q*z)*(η*g) := by
    have hT2 : T^2=4*(1+b*(q*z)^2+2*b*(q*z)*(η*g)) := by
      unfold T angularT
      rw [mul_pow,Real.sq_sqrt hRad.le]
      ring
    have hT02 : T₀^2=4*(1+b*(q*z)^2) := by
      unfold T₀ center
      rw [mul_pow,Real.sq_sqrt (by positivity)]
      ring
    rw [hT2,hT02]
    ring
  have hDiff : T-T₀=8*b*(q*z)*(η*g)/(T+T₀) := by
    apply (eq_div_iff (ne_of_gt (add_pos ht ht₀))).mpr
    linarith only [hsq,show (T-T₀)*(T+T₀)=T^2-T₀^2 by ring]
  change T-T₀=_
  rw [hDiff,hT,hT₀]
  unfold separatedDetuningFactorDot
  rw [h4,h6]
  have hD : 0 < highRoot b (separatedBandPointDot p)+Real.sqrt ((p 0)^2+b*z^2) := by
    have hR0 : 0 < highRoot b (separatedBandPointDot p) := by
      unfold highRoot
      rw [hR]
      positivity
    exact add_pos_of_pos_of_nonneg hR0 (Real.sqrt_nonneg _)
  field_simp [hq.ne',hD.ne']; ring

/-- Exact two dimensionless ratio-cutoff arguments used in §6.4. -/
theorem separatedNormalizedCutoff_arguments_dot {b σ q z η g L : ℝ}
    (hb : 0 < b) (hσ : 0 < σ) (hq : 0 < q) (hz : 0 < z) (hη : 0 < η)
    (hL : 0 < L) (hRad : 0 < 1+b*(q*z)^2+2*b*(q*z)*(η*g))
    (p : SeparatedAmplitudeChartDot) (h0 : p 0=1/q) (h1 : p 1=σ/q)
    (h3 : p 3=σ/η) (h4 : p 4=z) (h5 : p 5=η) (h6 : p 6=g) :
    (q*z)/σ=p 4/p 1 ∧
      (angularT b (q*z) (η*g)-center b (q*z))/(L*σ)=
        separatedDetuningFactorDot b p/(L*p 3) := by
  constructor
  · rw [h1,h4]
    field_simp [hq.ne',hσ.ne']
  · rw [separatedDetuningFactor_actual_dot hb hq hz hRad p h0 h4 h5 h6,h3]
    field_simp [hη.ne',hL.ne',hσ.ne']

/-- All normalized scalar cutoff factors used after the preliminary
central/temporal split. The fixed shell and ratio cutoff `χroot` is an
arbitrary prescribed smooth chart function (including the fixed temporal
band transition); the other factors
are literal normalized cutoff arguments (rather than a generic
bounded amplitude). -/
def separatedNormalizedCutoffsDot (b L : ℝ) (χTube ζ χz χg : ℝ→ℝ)
    (χroot : SeparatedAmplitudeChartDot→ℝ) (p : SeparatedAmplitudeChartDot) : ℝ :=
  χz (p 4)*χg (p 6)*χroot p*
    χTube (p 5*separatedDetuningFactorDot b p)*
    (1-separatedRatioCutoffDot ζ (p 4,p 1))*
    (1-separatedRatioCutoffDot ζ (separatedDetuningFactorDot b p,L*p 3))

def separatedNormalizedCutoffDomainDot (b : ℝ) : Set SeparatedAmplitudeChartDot :=
  separatedResidualDomainDot b ∩ {p | p 6≠0}

theorem separatedNormalizedCutoffs_smoothOn_dot {b L : ℝ} (hb : 0 < b)
    {χTube ζ χz χg : ℝ→ℝ} (hTube : ContDiff ℝ ∞ χTube) (hζ : ContDiff ℝ ∞ ζ)
    (hζ0 : ∀ x, 2≤|x| → ζ x=0) (hz : ContDiff ℝ ∞ χz) (hg : ContDiff ℝ ∞ χg)
    {χroot : SeparatedAmplitudeChartDot→ℝ} (hroot : ContDiff ℝ ∞ χroot) :
    ContDiffOn ℝ ∞ (separatedNormalizedCutoffsDot b L χTube ζ χz χg χroot)
      (separatedNormalizedCutoffDomainDot b) := by
  let U := separatedNormalizedCutoffDomainDot b
  let D := separatedDetuningFactorDot b
  have hD : ContDiffOn ℝ ∞ D U := (separatedDetuningFactor_smoothOn_dot hb).mono
    inter_subset_left
  have hratio := separatedRatioCutoff_smoothOn_dot hζ (by norm_num : (0:ℝ)<2) hζ0
  have hPT : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => (p 4,p 1)) := by fun_prop
  have hT : ContDiffOn ℝ ∞ (fun p : SeparatedAmplitudeChartDot =>
      separatedRatioCutoffDot ζ (p 4,p 1)) U :=
    hratio.comp hPT.contDiffOn (fun p hp =>
      (show 0 < p 4 from (show separatedBandPointDot p∈normalizedDomain b from hp.1).1).ne')
  have hPL : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => L*p 3) := by fun_prop
  have hI : ContDiffOn ℝ ∞ (fun p : SeparatedAmplitudeChartDot =>
      separatedRatioCutoffDot ζ (D p,L*p 3)) U :=
    hratio.comp (hD.prodMk hPL.contDiffOn) (fun p hp =>
      separatedDetuningFactor_nonzero_dot hb p hp.1 hp.2)
  have hη : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => p 5) := by fun_prop
  have hO : ContDiffOn ℝ ∞ (fun p => χTube (p 5*D p)) U :=
    hTube.comp_contDiffOn (hη.contDiffOn.mul hD)
  have hZ : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => p 4) := by fun_prop
  have hG : ContDiff ℝ ∞ (fun p : SeparatedAmplitudeChartDot => p 6) := by fun_prop
  have hBase : ContDiffOn ℝ ∞ (fun p : SeparatedAmplitudeChartDot =>
      χz (p 4)*χg (p 6)*χroot p) U :=
    ((hz.comp hZ).contDiffOn.mul (hg.comp hG).contDiffOn).mul hroot.contDiffOn
  have hBaseO := hBase.mul hO
  exact (hBaseO.mul (contDiffOn_const.sub hT)).mul (contDiffOn_const.sub hI)

theorem separatedNormalizedCutoffs_actual_dot {b σ q z η g L : ℝ} (hb : 0 < b)
    (hσ : 0 < σ) (hq : 0 < q) (hz : 0 < z) (hη : 0 < η) (hL : 0 < L)
    (hRad : 0 < 1+b*(q*z)^2+2*b*(q*z)*(η*g))
    (p : SeparatedAmplitudeChartDot) (h0 : p 0=1/q) (h1 : p 1=σ/q)
    (h3 : p 3=σ/η) (h4 : p 4=z) (h5 : p 5=η) (h6 : p 6=g)
    (χTube ζ χz χg : ℝ→ℝ) (χroot : SeparatedAmplitudeChartDot→ℝ) :
    separatedNormalizedCutoffsDot b L χTube ζ χz χg χroot p =
      χz z*χg g*χroot p*
        χTube (angularT b (q*z) (η*g)-center b (q*z))*
      (1-ζ ((q*z)/σ))*
      (1-ζ ((angularT b (q*z) (η*g)-center b (q*z))/(L*σ))) := by
  obtain ⟨hT,hI⟩ := separatedNormalizedCutoff_arguments_dot hb hσ hq hz hη hL
    hRad p h0 h1 h3 h4 h5 h6
  have hp1 : p 1≠0 := by rw [h1]; positivity
  have hp3 : L*p 3≠0 := by rw [h3]; positivity
  unfold separatedNormalizedCutoffsDot separatedRatioCutoffDot
  simp only [ite_eq_right hp1,ite_eq_right hp3]
  rw [h4,h6,h5,←separatedDetuningFactor_actual_dot hb hq hz hRad p h0 h4 h5 h6]
  rw [h4] at hT
  rw [←hT,←hI]

#print axioms separatedResidualDomain_open_dot
#print axioms separatedResidualChart_smoothOn_dot
#print axioms separatedResidualChart_actual_dot
#print axioms separatedDetuningFactor_smoothOn_dot
#print axioms separatedDetuningFactor_nonzero_dot
#print axioms separatedDetuningFactor_actual_dot
#print axioms separatedNormalizedCutoff_arguments_dot
#print axioms separatedNormalizedCutoffs_smoothOn_dot
#print axioms separatedNormalizedCutoffs_actual_dot

end Wigner.Opposing.Tube
