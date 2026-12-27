module
public import WignerOpposingSeparatedPhysicalEnergyDot

@[expose] public section

/-! Literal §6.6 unequal band: one common constant, exact original
normalized scalar and Gaussian, actual full oscillatory g phase,
sixfold detuning integration and two radial Plancherel factors. -/
noncomputable section
namespace Wigner.Opposing.Tube

open Real Complex Set MeasureTheory SchwartzMap
open scoped SchwartzMap ContDiff

def separatedBandADot (high : Bool) (b q η g z : ℝ) : ℝ :=
  if high then highA b ((1/q,η*g),z) else separatedIntermediateADot b (η*g) z

def separatedBandCDot (high : Bool) (b q η g z : ℝ) : ℝ :=
  if high then highC b ((1/q,η*g),z) else separatedIntermediateCDot b (η*g) z

def separatedBandOutWaveDot (high : Bool) (b q R η g : ℝ) : ℝ :=
  if high then -(R*q^2)*(1/(2*Real.sqrt b)-η*g/2) else 0

def separatedBandInWaveDot (high : Bool) (b q R η g : ℝ) : ℝ :=
  if high then -(R*q^2)*(-1/(2*Real.sqrt b)-η*g/2) else 0

def separatedBandWeightDot (high : Bool) (q : ℝ) (j : ℕ) : ℝ :=
  if high then q^((j:ℝ)/2-2) else 1

theorem separatedBandWeight_nonneg_dot (high : Bool) {q : ℝ} (hq : 0<q) (j : ℕ) :
    0≤separatedBandWeightDot high q j := by
  cases high <;> simp [separatedBandWeightDot,Real.rpow_nonneg hq.le]

/-- The two z-slope channels used in the fixed-(g,theta) estimate.
Only ordinary one-dimensional scalar derivative data are specified. -/
def SeparatedBandSlopesDot (high : Bool) (b q η l u G m : ℝ) : Prop :=
  ∀ g∈Icc (-G) G, ∃ a c da dc : ℝ→ℝ,
    Continuous a ∧ Continuous c ∧
    (∀ z∈Icc l u,a z=separatedBandADot high b q η g z ∧
      c z=separatedBandCDot high b q η g z) ∧
    (∀ z∈Icc l u,HasDerivAt a (da z) z ∧ HasDerivAt c (dc z) z ∧
      m≤da z ∧ m≤dc z)

theorem separatedPhysicalEnergy_after_eq_band_pair_dot
    (high : Bool) {b q R η k n θ g W : ℝ} (hb : 0<b) (hq : 0<q) (hW : 0<W)
    (hIntermediate : high=false → q=1)
    (r H B : SeparatedAmplitudeChartDot→ℂ) (f v : 𝓢(ℝ,ℂ))
    (a c : ℝ→ℝ) (w : ℝ×ℝ×ℝ)
    (hz : 0<w.1) (hU : 0≤w.2.1) (hV : 0≤w.2.2)
    (hRad : 0<1+b*(q*w.1)^2+2*b*(q*w.1)*(η*g))
    (hHigh : high=true → (((1/q,η*g),w.1):BandPoint)∈normalizedDomain b)
    (ha : a w.1=separatedBandADot high b q η g w.1)
    (hc : c w.1=separatedBandCDot high b q η g w.1) :
    separatedPhysicalEnergyAfterIBPDot r H B b q R η k n f v θ g w =
      separatedBandPairIntegrandDot
        (separatedPostPhysicalRectangleDot r H B (q^2) (R*q^2*η) 6 W
          (1/q) (1/(R*q)) (1/R) k η g (q/R) θ)
        (separatedTemporalWaveDot (R*q) n θ) a c (R*q) W
        (separatedBandOutWaveDot high b q R η g) (separatedBandInWaveDot high b q R η g)
        f v w := by
  unfold separatedPhysicalEnergyAfterIBPDot separatedBandPairIntegrandDot
  rw [separatedPostPhysicalRectangle_energy_dot hW]
  unfold separatedPostAngularDot separatedPhysicalEnergyPointDot
  rw [ha,hc]
  cases high
  · obtain hq' := hIntermediate rfl
    subst q
    have hw := separatedIntermediate_wave_factor_dot (b:=b) (R:=R) (z:=w.1)
      (η:=η) (X:=Real.sqrt w.2.1) (Y:=Real.sqrt w.2.2) (θ:=θ) (n:=n) (g:=g)
      hb.ne' hz.ne' (by simpa using hRad.le)
    have hrad' : 0≤1+b*w.1^2+2*b*w.1*(η*g) := by simpa using hRad.le
    obtain ⟨hA,hC⟩ := separatedIntermediate_coefficients_actual_dot hb.ne' hz.ne' hrad'
    rw [separatedPhysicalEnergyPhaseDot]
    simp only [one_mul,one_pow,mul_one] at hw ⊢
    rw [hw,←hA,←hC,Real.sq_sqrt hU,Real.sq_sqrt hV]
    simp [separatedBandADot,separatedBandCDot,separatedBandOutWaveDot,separatedBandInWaveDot,
      separatedAngularExponentDot,separatedPhysicalChartPointDot,separatedTemporalWaveDot,
      separatedEnergyWaveDot,Flandrin.OpposingCutoff.wave,Complex.exp_zero]
    ring
  · rw [separatedPhysicalEnergyPhaseDot,separatedHigh_wave_factor_dot hb hq hz hRad (hHigh rfl)]
    rw [Real.sq_sqrt hU,Real.sq_sqrt hV]
    simp [separatedBandADot,separatedBandCDot,separatedBandOutWaveDot,separatedBandInWaveDot,
      separatedAngularExponentDot,separatedPhysicalChartPointDot,separatedTemporalWaveDot,
      separatedEnergyWaveDot,Flandrin.OpposingCutoff.wave]
    ring

def separatedPhysicalBandPairDot (B H : SeparatedAmplitudeChartDot→ℂ)
    (high : Bool) (b q R η k n G l u W : ℝ) (j : ℕ) (f v : 𝓢(ℝ,ℂ)) : ℂ :=
  (((R*q)*separatedBandWeightDot high q j:ℝ):ℂ)*
    ∫ θ in Icc (0:ℝ) (2*Real.pi), ∫ g in Ioc (-G) G,
      ∫ w,separatedPhysicalEnergyIntegrandDot B H b q R η k n f v θ g w
        ∂separatedFiniteEnergyMeasureDot l u W

/-- Actual unequal-energy band pairing bound. All constants are
independent of R,q,eta, the angular index, and the two energy tests.
Scalar chart slopes and compact support are explicit; there is no
operator-norm or Fourier-coefficient bound in the assumptions. -/
theorem separatedPhysicalBand_pair_bound_dot {b M τ₀ z₀ g₀ E ρ G l u W m : ℝ}
    (hb : 1≤b) (hτ₀ : 0<τ₀) (hz₀ : 0<z₀) (hE : 0<E)
    (hd : 0<separatedSlopeLowerDot τ₀*E/4)
    (hρ : 0≤ρ) (hρ' : ρ≤separatedSlopeLowerDot τ₀/2)
    (hG : 0<G) (hMG : M<G) (hW : M<W) (hW0 : 0<W) (hl : z₀≤l) (hm : 0<m)
    {B H : SeparatedAmplitudeChartDot→ℂ} (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H)
    (hSupp : ∀ p∉separatedCompactChartDot M b z₀ g₀ E ρ,B p=0)
    (hNeg : ∀ p∈separatedCompactChartDot M b z₀ g₀ E ρ,(H p).re≤ -E/8) :
    ∃ C : ℝ,0≤C ∧ ∀ (high : Bool) (q R η k n : ℝ) (j : ℕ),
      0<q → 0<R → 1≤R*q^2*η → (high=false → q=1) → τ₀≤q*l →
      (∀ g∈Icc (-G) G,|η*g|≤q*l/4) →
      (∀ g∈Icc (-G) G,∀ z∈Icc l u,
        high=true → (((1/q,η*g),z):BandPoint)∈normalizedDomain b) →
      SeparatedBandSlopesDot high b q η l u G m →
      ∀ f v : 𝓢(ℝ,ℂ), HasCompactSupport (f:ℝ→ℂ) → HasCompactSupport (v:ℝ→ℂ) →
      tsupport (f:ℝ→ℂ)⊆Ioo 0 (W^2) → tsupport (v:ℝ→ℂ)⊆Ioo 0 (W^2) →
      ‖separatedPhysicalBandPairDot B H high b q R η k n G l u W j f v‖≤
        C*separatedBandWeightDot high q j/(R*q^2*η)^2*
          Real.sqrt (∫ U,‖f U‖^2)*Real.sqrt (∫ V,‖v V‖^2) := by
  let r := separatedAmplitudeReciprocalDot b τ₀ z₀ E
  have hb0 : 0<b := zero_lt_one.trans_le hb
  have hr := separatedAmplitudeReciprocal_smooth_dot hb0 hz₀ hd
  obtain ⟨C₀,hC₀,hFixed⟩ := separatedFixedDetuningAngle_pair_bound_dot hr hH hB hW hW0 hE hNeg hSupp 6
  let S := ∑' s : ℤ×ℤ,separatedFourierWeightDot s.1*separatedFourierWeightDot s.2
  have hS : 0≤S := tsum_nonneg (fun _ => mul_nonneg (separatedFourierWeight_nonneg_dot _)
    (separatedFourierWeight_nonneg_dot _))
  let C := 16*(2*G)*(2*Real.pi)*(2*Real.pi/m)*C₀*S
  refine ⟨C,by unfold C; positivity,?_⟩
  intro high q R η k n j hq hR hμ hInter hτ hγ hHigh hSlope f v fC vC fS vS
  let μ := R*q^2*η
  let lam := R*q
  let P := separatedBandWeightDot high q j
  let F := separatedPhysicalEnergyIntegrandDot B H b q R η k n f v
  let H1 := separatedPhysicalEnergyAfterIBPDot r H B b q R η k n f v
  let D := (2*Real.pi/m)*C₀*S*Real.sqrt (∫ U,‖f U‖^2)*Real.sqrt (∫ V,‖v V‖^2)
  have hlam : 0<lam := by unfold lam; positivity
  have hP : 0≤P := separatedBandWeight_nonneg_dot high hq j
  have hD : 0≤D := by unfold D; positivity
  have hRad (g : ℝ) (hg : g∈Icc (-G) G) (z : ℝ) (hz : z∈Icc l u) :
      0<1+b*(q*z)^2+2*b*(q*z)*(η*g) := by
    have hzτ : τ₀≤q*z := hτ.trans (mul_le_mul_of_nonneg_left hz.1 hq.le)
    have hγ' : |η*g|≤q*z/4 := (hγ g hg).trans (by
      linarith [mul_le_mul_of_nonneg_left hz.1 hq.le])
    exact (separatedT_lower_dot hb hτ₀ hzτ hγ').2.2
  have hc (θ : ℝ) := separatedPhysicalEnergyIntegrands_continuousOn_dot (R:=R) hr hH hB hb0.ne' hq
    (hz₀.trans_le hl) (fun g hg z hz => (hRad g hg z hz).le) (θ:=θ) (k:=k) (n:=n) (W:=W) f v
  have hI (θ : ℝ) (hθ : θ∈Icc (0:ℝ) (2*Real.pi)) (w : ℝ×ℝ×ℝ)
      (hw : w∈separatedFiniteEnergyBoxDot l u W) :
      ((μ:ℂ)*Complex.I)^6*(∫ g in -G..G,F θ g w)=∫ g in -G..G,H1 θ g w :=
    separatedPhysicalEnergy_six_ibp_dot hb hq hτ₀ hz₀ hE hd hρ hρ' hG hMG hl hτ hγ hB hH hSupp f v w hw
  have hFix (θ : ℝ) (hθ : θ∈Icc (0:ℝ) (2*Real.pi)) (g : ℝ) (hg : g∈Ioc (-G) G) :
      ‖(lam:ℂ)*(∫ w,H1 θ g w ∂separatedFiniteEnergyMeasureDot l u W)‖≤D*(1+μ)^4 := by
    have hg' : g∈Icc (-G) G := Ioc_subset_Icc_self hg
    obtain ⟨a,c,da,dc,hac,hcc,hEq,hDeriv⟩ := hSlope g hg'
    let J := separatedBandPairIntegrandDot
      (separatedPostPhysicalRectangleDot r H B (q^2) μ 6 W
        (1/q) (1/(R*q)) (1/R) k η g (q/R) θ)
      (separatedTemporalWaveDot lam n θ) a c lam W (separatedBandOutWaveDot high b q R η g)
        (separatedBandInWaveDot high b q R η g) f v
    have hEqInt : (∫ w,H1 θ g w ∂separatedFiniteEnergyMeasureDot l u W) =
        ∫ w,J w ∂(volume.restrict (Icc l u)).prod (volume.prod volume) := by
      calc
        _ = ∫ w,J w ∂separatedFiniteEnergyMeasureDot l u W := by
          apply integral_congr_ae
          filter_upwards [separatedFiniteEnergyBox_ae_dot l u W] with w hw
          exact separatedPhysicalEnergy_after_eq_band_pair_dot high hb0 hq hW0 hInter r H B f v a c w
            ((hz₀.trans_le hl).trans_le hw.1.1) hw.2.1.1 hw.2.2.1
            (hRad g hg' w.1 hw.1) (hHigh g hg' w.1 hw.1) (hEq w.1 hw.1).1 (hEq w.1 hw.1).2
        _ = _ := separatedFiniteEnergy_integral_eq_dot l u W J (by
          intro w hw
          rcases hw with hU|hV
          · have hf : f w.2.1=0 := by
              by_contra h; exact hU (fS (subset_tsupport _ h))
            simp [J,separatedBandPairIntegrandDot,hf]
          · have hv : v w.2.2=0 := by
              by_contra h; exact hV (vS (subset_tsupport _ h))
            simp [J,separatedBandPairIntegrandDot,hv])
    rw [hEqInt]
    have hh := hFixed (q^2) μ (by positivity) (zero_le_one.trans hμ)
      (1/q) (1/(R*q)) (1/R) k η g (q/R) θ n lam m l u
      (separatedBandOutWaveDot high b q R η g) (separatedBandInWaveDot high b q R η g)
        hlam hm a da c dc (fun z hz => (hDeriv z hz).1) (fun z hz => (hDeriv z hz).2.1)
        hac hcc (fun z hz => (hDeriv z hz).2.2.1) (fun z hz => (hDeriv z hz).2.2.2) f v fC vC fS vS
    apply hh.trans_eq
    unfold D S
    ring
  have hh := separatedFiniteBand_integrate_pair_dot (l:=l) (u:=u) (W:=W)
    (a:=-G) (c:=G) (A:=0) (B:=2*Real.pi) (μ:=μ) (lam:=lam) (P:=P) (D:=D)
    (by linarith) (by positivity) hμ hlam hP hD F H1
    (fun θ _ => (hc θ).1) (fun θ _ => (hc θ).2) hI hFix
  unfold separatedPhysicalBandPairDot
  apply hh.trans_eq
  unfold C D P μ
  ring

#print axioms separatedBandWeight_nonneg_dot
#print axioms separatedPhysicalEnergy_after_eq_band_pair_dot
#print axioms separatedPhysicalBand_pair_bound_dot

end Wigner.Opposing.Tube
