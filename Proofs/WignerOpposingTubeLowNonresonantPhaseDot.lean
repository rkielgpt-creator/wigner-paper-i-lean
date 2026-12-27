module
public import WignerOpposingTubeLowNonresonantExtensionDot
public import OpposingLowEstimate

@[expose] public section

/-! # Literal nonresonant low-band phase and compact annulus

Connect the preceding normalized reciprocal and g-IBP to the existing
author Low.Params, Low.Valid, Low.Band and actual undamped phase.
The signed annular g coordinate is not replaced by eta. A factor
wave(-n*theta) is independent of g and belongs in the angular amplitude.
The small/large eta/q alternatives below are the nonresonant ranges
only; no intermediate or resonant branch is claimed. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Filter
open scoped ContDiff Interval BigOperators
open Flandrin.OpposingTemporal.Stationary.Low

def lowNonresWithGDot (s : Params) (g : ℝ) : Params := {s with g:=g}

def lowNonresPhaseDot (β : ℝ) (s : Params) (z U W g : ℝ) : ℝ :=
  s.R*s.q*z + angularPhaseInGamma β (s.q*z) (s.R*U)
    (s.R*s.q^2*s.rho^2*W) s.theta (s.eta*g)

theorem lowNonres_rad_bounds_dot {β q η z g : ℝ}
    (hβ : 0<β) (hq : 0<q) (hη : 0≤η)
    (hz : 0≤z) (hz' : z≤2) (hg : |g|≤2)
    (hs : 4*β*q^2+8*β*q*η≤1/2) :
    (1/2:ℝ)≤1+β*(q*z)^2+2*β*(q*z)*(η*g) ∧
      1+β*(q*z)^2+2*β*(q*z)*(η*g)≤3/2 := by
  have hz2 : z^2≤4 := by
    exact (pow_le_pow_left₀ hz hz' 2).trans (by norm_num)
  have hA : β*(q*z)^2≤4*β*q^2 := by
    calc
      _ = (β*q^2)*z^2 := by ring
      _ ≤ (β*q^2)*4 := mul_le_mul_of_nonneg_left hz2 (by positivity)
      _ = _ := by ring
  have hG : |2*β*(q*z)*(η*g)|≤8*β*q*η := by
    have hzg : z*|g|≤(2:ℝ)*2 :=
      mul_le_mul hz' hg (abs_nonneg _) (by norm_num)
    calc
      _ = (2*β*q*η)*(z*|g|) := by
        simp only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
          abs_of_nonneg hβ.le,abs_of_nonneg hq.le,abs_of_nonneg hz,
          abs_of_nonneg hη]
        ring
      _ ≤ (2*β*q*η)*(2*2) := mul_le_mul_of_nonneg_left hzg (by positivity)
      _ = _ := by ring
  have hA0 : 0≤β*(q*z)^2 := by positivity
  constructor <;> nlinarith only [hA,hA0,(abs_le.mp hG).1,(abs_le.mp hG).2,hs]

/-- The detuning phase used in g-IBP is literally lambda times the
author's temporal phase. The exact coefficient and gamma identities
are reused, not postulated. -/
theorem lowNonres_author_phase_eq_dot {β δ μ z U W : ℝ} {s : Params} {g : ℝ}
    (hb : Band β δ μ) (hv : Valid δ (lowNonresWithGDot s g))
    (hz : z∈times) (hU : 0≤U) (hW : 0≤W) :
    lowNonresPhaseDot β s z U W g =
      s.lambda*(lowNonresWithGDot s g).phase β z W U := by
  let t := (lowNonresWithGDot s g).time β z
  have hβ := zero_lt_one.trans_le hb.base
  have hq : 0<s.q := hv.qpos
  have hR : 0<s.R := zero_lt_one.trans_le hv.radius
  have hρ : 0<s.rho := hv.radial
  have hγ : gamma β (s.q*z) t=s.eta*g := hv.detuning hb hz
  have ht : 0<t := hv.time_pos hb hz
  have ht' : t=angularT β (s.q*z) (s.eta*g) := by
    unfold angularT
    rw [← hγ]
    exact gamma_center hβ (mul_pos hq (times_pos hz)) ht.le
  obtain ⟨hA,hC⟩ := hv.time_coefficients hb hz
  change (lowNonresWithGDot s g).alphaZ β z=alpha β (s.q*z) t/s.q at hA
  change (lowNonresWithGDot s g).gammaZ β z=s.q*beta β (s.q*z) t at hC
  unfold lowNonresPhaseDot Params.phase Params.lambda
  rw [hA,hC]
  unfold angularPhaseInGamma alpha beta
  rw [← ht',hγ]
  rw [show (s.R*U)*(s.R*s.q^2*s.rho^2*W)=(s.R*s.q*s.rho)^2*(U*W) by ring,
    Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0≤s.R*s.q*s.rho)]
  simp only [Params.detune,lowNonresWithGDot]
  field_simp [hq.ne',hβ.ne',(times_pos hz).ne'] <;> ring

theorem lowNonres_author_phase_derivative_dot {β δ μ z U W : ℝ}
    {s : Params} {g : ℝ}
    (hb : Band β δ μ) (hv : Valid δ (lowNonresWithGDot s g))
    (hz : z∈times) (hU : 0≤U) (hW : 0≤W) :
    HasDerivAt (lowNonresPhaseDot β s z U W)
      (s.lambda*s.eta*lowNonresScaleDot s.q s.eta*
        lowNonresNormalizedDerivativeDot β
          (lowNonresPointDot s.q s.eta s.rho z g U W s.theta)) g := by
  have h := lowNonres_actual_phase_derivative_dot
    (b:=β) (R:=s.R) (q:=s.q) (η:=s.eta) (ρ:=s.rho)
    (z:=z) (g:=g) (U:=U) (W:=W) (θ:=s.theta)
    (t:=(lowNonresWithGDot s g).time β z)
    (zero_lt_one.trans_le hb.base) (zero_le_one.trans hv.radius)
    hv.qpos (times_pos hz) hv.radial.le hU hW
    (hv.time_pos hb hz) (hv.detuning hb hz)
  exact h.const_add _

/-- Fixed enlarged chart norm. It bounds the independent ratio
coordinates as well as the physical compact angular/energy variables. -/
def lowNonresChartRadiusDot (U1 W1 Θ : ℝ) : ℝ := max 2 (max U1 (max W1 Θ))

theorem lowNonres_chart_norm_dot {q η ρ z g U W θ U1 W1 Θ : ℝ}
    (hq : 0<q) (hq' : q≤1) (hη : 0<η) (hη' : η≤1)
    (hρ : 0≤ρ) (hρη : ρ≤η) (hz : 0≤z) (hz' : z≤2) (hg : |g|≤2)
    (hU : 0≤U) (hU1 : U≤U1) (hW : 0≤W) (hW1 : W≤W1)
    (hθ : |θ|≤Θ) :
    ‖lowNonresPointDot q η ρ z g U W θ‖≤lowNonresChartRadiusDot U1 W1 Θ := by
  let M := lowNonresChartRadiusDot U1 W1 Θ
  let D := lowNonresScaleDot q η
  have hD : 0<D := lowNonresScale_pos_dot hq
  have hqD : 0≤q/D := div_nonneg hq.le hD.le
  have hηD : 0≤η/D := div_nonneg hη.le hD.le
  have hρD : 0≤ρ/D := div_nonneg hρ hD.le
  have hqD' : q/D≤1 := (div_le_iff₀ hD).mpr (by
    rw [one_mul]; exact (le_max_left q η))
  have hηD' : η/D≤1 := (div_le_iff₀ hD).mpr (by
    rw [one_mul]; exact (le_max_right q η))
  have hρD' : ρ/D≤1 := (div_le_iff₀ hD).mpr (by
    rw [one_mul]; exact hρη.trans (le_max_right q η))
  have hM : 2≤M := le_max_left _ _
  have hM1 : 1≤M := (by norm_num : (1:ℝ)≤2).trans hM
  have hMU : U1≤M := (le_max_left U1 (max W1 Θ)).trans (le_max_right _ _)
  have hMW : W1≤M := ((le_max_left W1 Θ).trans (le_max_right U1 _)).trans (le_max_right _ _)
  have hMθ : Θ≤M := ((le_max_right W1 Θ).trans (le_max_right U1 _)).trans (le_max_right _ _)
  change ‖lowNonresPointDot q η ρ z g U W θ‖≤M
  apply (pi_norm_le_iff_of_nonneg ((by norm_num : (0:ℝ)≤2).trans hM)).mpr
  intro i
  fin_cases i <;> simp [lowNonresPointDot,
    Real.norm_eq_abs,abs_of_pos (show 0 < lowNonresScaleDot q η from hD),abs_of_nonneg hq.le,abs_of_nonneg hη.le,abs_of_nonneg hρ,
    abs_of_nonneg hqD,abs_of_nonneg hηD,abs_of_nonneg hρD,abs_of_nonneg hz,
    abs_of_nonneg hU,abs_of_nonneg hW]
  all_goals first
    | exact hq'.trans hM1
    | exact hη'.trans hM1
    | exact hρη.trans (hη'.trans hM1)
    | exact hqD'.trans hM1
    | exact hηD'.trans hM1
    | exact hρD'.trans hM1
    | exact hz'.trans hM
    | exact hg.trans hM
    | exact hU1.trans hMU
    | exact hW1.trans hMW
    | exact hθ.trans hMθ

/-- Actual chart properties on the annular nonresonant small-input
band. Positive lower energy for BOTH U and W is essential for mixed
jets of the square-root term. The small radial input condition gives
rho<=eta; it is not an extra independent scale assumption. -/
theorem lowNonres_actual_chart_bounds_dot
    {β δ μ z U W g u0 U1 w0 W1 Θ K0 : ℝ} {s : Params}
    (hb : Band β δ μ) (hv : Valid δ (lowNonresWithGDot s g))
    (hz : z∈Icc (1/2:ℝ) 2)
    (hη : 0<s.eta) (hη' : s.eta≤1)
    (hs : 4*β*s.q^2+8*β*s.q*s.eta≤1/2)
    (hu0 : 0<u0) (hw0 : 0<w0) (hU0 : u0≤U) (hU1 : U≤U1)
    (hW0 : w0≤W) (hW1 : W≤W1) (hθ : |s.theta|≤Θ)
    (hg0 : 1/2≤|g|) (hg1 : |g|≤2)
    (hK : 2*detuningRatioCutoff u0 U1 W1≤K0)
    (hsmall : K0*s.rho≤s.eta) (hBand : s.eta≤s.q/64 ∨ 32*s.q≤s.eta) :
    let p := lowNonresPointDot s.q s.eta s.rho z g U W s.theta
    ‖p‖≤lowNonresChartRadiusDot U1 W1 Θ ∧
      (1/4:ℝ)≤lowNonresRadDot β p ∧
      u0/120≤|lowNonresNormalizedDerivativeDot β p| := by
  have hz0 : 0<z := by linarith [hz.1]
  have hz' : z∈times := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hβ := zero_lt_one.trans_le hb.base
  have hq : 0<s.q := hv.qpos
  have hq' : s.q≤1 := hv.upper.trans hb.small
  have hρ : 0<s.rho := hv.radial
  have hU : 0<U := hu0.trans_le hU0
  have hW : 0<W := hw0.trans_le hW0
  have hcut : 1≤detuningRatioCutoff u0 U1 W1 := by
    unfold detuningRatioCutoff
    have hU' : 0≤U1 := hU.le.trans hU1
    have hW' : 0≤W1 := hW.le.trans hW1
    have h : 0≤240*(2*W1+Real.sqrt (U1*W1))/u0 := by positivity
    linarith
  have hK1 : 1≤K0 := by linarith
  have hρη : s.rho≤s.eta :=
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hK1 hρ.le : s.rho≤K0*s.rho).trans hsmall
  have hrad := lowNonres_rad_bounds_dot hβ hq hη.le hz0.le hz.2 hg1 hs
  let t := (lowNonresWithGDot s g).time β z
  have hγ : gamma β (s.q*z) t=s.eta*g := hv.detuning hb hz'
  have ht0 : 0<t := hv.time_pos hb hz'
  have htEq : t=2*Real.sqrt (1+β*(s.q*z)^2+2*β*(s.q*z)*(s.eta*g)) := by
    rw [← hγ]
    exact gamma_center hβ (mul_pos hq hz0) ht0.le
  have ht : 1≤t := by
    rw [htEq]
    have hh : (1/2:ℝ)≤Real.sqrt
        (1+β*(s.q*z)^2+2*β*(s.q*z)*(s.eta*g)) :=
      Real.le_sqrt_of_sq_le (by nlinarith only [hrad.1])
    linarith
  have ht' : t≤3 := by
    rw [htEq]
    have hh : Real.sqrt
        (1+β*(s.q*z)^2+2*β*(s.q*z)*(s.eta*g))≤(3/2:ℝ) :=
      Real.sqrt_le_iff.mpr ⟨by norm_num,by nlinarith only [hrad.2]⟩
    linarith
  refine ⟨lowNonres_chart_norm_dot hq hq' hη hη' hρ.le hρη hz0.le hz.2 hg1
    hU.le hU1 hW.le hW1 hθ,?_,?_⟩
  · change (1/4:ℝ)≤1+β*(s.q*z)^2+2*β*(s.q*z)*(s.eta*g)
    exact (by norm_num : (1/4:ℝ)≤1/2).trans hrad.1
  · exact lowNonres_normalized_lower_dot hb.base hq hq' hη hz.1 hz.2 ht ht'
      hγ hρ.le hv.small hu0 hU0 hU1 hW.le hW1 hg0 hg1 hK hsmall hBand

#print axioms lowNonres_rad_bounds_dot
#print axioms lowNonres_author_phase_eq_dot
#print axioms lowNonres_author_phase_derivative_dot
#print axioms lowNonres_chart_norm_dot
#print axioms lowNonres_actual_chart_bounds_dot
end Wigner.Opposing.Tube
