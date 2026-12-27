module
public import WignerOpposingTubeFixedDressedDot
public import Mathlib.Tactic.LinearCombination
@[expose] public section

/-! Literal scalar angular kernel factorization for actual physical
intermediate/high retained bands. The common angular area constant
is π when using the unnormalized full θ integral; this file handles
the factor BEFORE that common constant. At q=1 the same formula
is the intermediate chart, with two pure radial phases at fixed g
removed only after the signed phase decomposition. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Real
open scoped BigOperators ContDiff

def tubeBandAlphaInf (b γ:ℝ):ℝ:=1/(2*Real.sqrt b)-γ/2
def tubeBandBetaInf (b γ:ℝ):ℝ:= -1/(2*Real.sqrt b)-γ/2

def tubeHighBandPrefactor (R q:ℝ) (j:ℕ):ℂ:=
  ((R*q:ℝ):ℂ)*(q:ℂ)^((j:ℂ)/2)/(q:ℂ)^2

theorem tube_high_band_prefactor_norm {R q:ℝ} (hR:0<R) (hq:0<q) (j:ℕ):
    ‖tubeHighBandPrefactor R q j‖=(R*q)*q^((j:ℝ)/2)/q^2:=by
  unfold tubeHighBandPrefactor
  rw [norm_div,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hq,norm_pow,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos (mul_pos hR hq),abs_of_pos hq]
  congr 2
  simp [Complex.div_re]

def tubeHighOscPhase (b q η g z U V θ:ℝ):ℝ:=
  z-highA b ((1/q,η*g),z)*U-highC b ((1/q,η*g),z)*V+
    q*η*g*Real.sqrt U*Real.sqrt V*Real.cos θ

def tubeHighRadialPhase (b R q η g U V:ℝ):ℝ:=
  -(R*q^2)*(tubeBandAlphaInf b (η*g)*U+tubeBandBetaInf b (η*g)*V)

/-- Exact scaling of all three quadratic quantities for the physical
output X=√U e₁ and input Y=√V(cosθ,sinθ,0,0). -/
theorem tube_high_polar_scale_exact {R U V:ℝ} (hR:0≤R) (hU:0≤U) (hV:0≤V)
    (q θ:ℝ):
    let X:=polarX (Real.sqrt U)
    let Y:=polarY (Real.sqrt V) θ
    let x:=fun i:Fin 4=>q*Real.sqrt R*X i
    let y:=fun i:Fin 4=>q*Real.sqrt R*Y i
    squareNorm x=R*q^2*U ∧ squareNorm y=R*q^2*V ∧
      scalarProd x y=R*q^2*Real.sqrt U*Real.sqrt V*Real.cos θ:=by
  intro X Y x y
  have hX:squareNorm X=U:=by
    unfold X squareNorm polarX
    simp [Fin.sum_univ_four,Real.sq_sqrt hU]
  have hY:squareNorm Y=V:=by
    unfold Y squareNorm polarY
    simp only [Fin.sum_univ_four]
    norm_num
    simp only [mul_pow,Real.sq_sqrt hV]
    nlinarith only [congrArg (fun r:ℝ=>V*r) (Real.cos_sq_add_sin_sq θ)]
  have hXY:scalarProd X Y=Real.sqrt U*Real.sqrt V*Real.cos θ:=by
    unfold X Y scalarProd polarX polarY
    simp [Fin.sum_univ_four] <;> ring
  constructor
  · unfold x
    rw [squareNorm_scale,mul_pow,Real.sq_sqrt hR,hX]
    ring
  constructor
  · unfold y
    rw [squareNorm_scale,mul_pow,Real.sq_sqrt hR,hY]
    ring
  · have hscale:scalarProd x y=(q*Real.sqrt R)^2*scalarProd X Y:=by
      unfold scalarProd x y
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    rw [hscale,mul_pow,Real.sq_sqrt hR,hXY]
    ring

theorem tube_high_undamped_exponent_exact {b R q z t U V θ:ℝ}
    (hb:0<b) (hR:0<R) (hq:0<q) (hz:0<z) (hU:0≤U) (hV:0≤V):
    let x:=fun i:Fin 4=>q*Real.sqrt R*polarX (Real.sqrt U) i
    let y:=fun i:Fin 4=>q*Real.sqrt R*polarY (Real.sqrt V) θ i
    exponent b (frequency 0 (q*z)) t x y =
      ((R*q^2*(-alpha b (q*z) t*U-beta b (q*z) t*V+
        gamma b (q*z) t*Real.sqrt U*Real.sqrt V*Real.cos θ):ℝ):ℂ)*Complex.I:=by
  intro x y
  obtain ⟨hx,hy,hxy⟩:=tube_high_polar_scale_exact hR.le hU hV q θ
  obtain ⟨ha,hc,hg⟩:=undamped_coefficients hb.ne' (mul_ne_zero hq.ne' hz.ne') t
  unfold exponent
  rw [ha,hc,hg,show squareNorm x=R*q^2*U from hx,
    show squareNorm y=R*q^2*V from hy,
    show scalarProd x y=R*q^2*Real.sqrt U*Real.sqrt V*Real.cos θ from hxy]
  push_cast
  ring

/-- Exact original phase, including the Fourier degree n and the
two radial phase factors. No truncation/high-frequency approximation. -/
theorem tube_high_phase_split_exact {b R q z t η g U V θ:ℝ}
    (hb:0<b) (hq:0<q) (hz:0<z) (ht:0<t)
    (hg:gamma b (q*z) t=η*g) (hsmall:0<1-b*(η*g)^2) (n:ℕ):
    R*q*z+R*q^2*(-alpha b (q*z) t*U-beta b (q*z) t*V+
      gamma b (q*z) t*Real.sqrt U*Real.sqrt V*Real.cos θ)-(n:ℝ)*θ=
        (R*q)*tubeHighOscPhase b q η g z U V θ-(n:ℝ)*θ+
          tubeHighRadialPhase b R q η g U V:=by
  have hP:((1/q,gamma b (q*z) t),z)∈normalizedDomain b:=by
    rw [hg]
    exact tube_band_domain_exact hb hz hsmall
  obtain ⟨ha,hc⟩:=high_coefficients_exact hb hq hz ht hP
  rw [hg] at ha hc
  unfold tubeHighOscPhase tubeHighRadialPhase tubeBandAlphaInf tubeBandBetaInf
  rw [hg,ha,hc]
  ring

theorem tube_high_radial_phases_unit (b R q η g U V:ℝ):
    Complex.exp ((tubeHighRadialPhase b R q η g U V:ℂ)*Complex.I)=
      Complex.exp (((-(R*q^2)*tubeBandAlphaInf b (η*g)*U:ℝ):ℂ)*Complex.I)*
      Complex.exp (((-(R*q^2)*tubeBandBetaInf b (η*g)*V:ℝ):ℂ)*Complex.I) ∧
      ‖Complex.exp (((-(R*q^2)*tubeBandAlphaInf b (η*g)*U:ℝ):ℂ)*Complex.I)‖=1 ∧
      ‖Complex.exp (((-(R*q^2)*tubeBandBetaInf b (η*g)*V:ℝ):ℂ)*Complex.I)‖=1:=by
  refine ⟨?_,?_,?_⟩
  · rw [←Complex.exp_add]
    congr 1
    unfold tubeHighRadialPhase
    push_cast
    ring
  · exact Complex.norm_exp_ofReal_mul_I _
  · exact Complex.norm_exp_ofReal_mul_I _

/-- Before the common angular measure factor π, the actual undamped
phase, scalar Jacobian λP and residual exponent factor exactly into
the same source049 fixed amplitude and the original oscillatory
phase plus two pure radial factors. The signed detuning Jacobian
and η/C are retained as complex factors. -/
theorem tube_high_physical_integrand_exact (high:Bool) (e L Q:ℝ)
    (j n:ℕ) {R q z t η g U V θ:ℝ}
    (hR:0<R) (hq:0<q) (hz:0<z) (ht:0<t) (hη:0<η)
    (hU:0≤U) (hV:0≤V) (hg:gamma (shearB e) (q*z) t=η*g)
    (hsmall:0<1-shearB e*(η*g)^2)
    (χ:ℝ→ℂ) (ζ FreqMid:ℝ→ℝ) (D E:ℝ×ℝ→ℝ) (W:ℝ→ℝ):
    let b:=shearB e
    let σ:=1/R
    let τ:=q*z
    let X:=polarX (Real.sqrt U)
    let Y:=polarY (Real.sqrt V) θ
    let x:=fun i:Fin 4=>q*Real.sqrt R*X i
    let y:=fun i:Fin 4=>q*Real.sqrt R*Y i
    let p:=tubePhysicalChartPoint σ q η g z U V θ
    tubeWeight e σ τ t R j *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency σ τ)^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ)*(q:ℂ)*((R*q^2:ℝ):ℂ)*
      ((η:ℂ)/coeffC b (frequency σ τ) t) *
      χ (t-center b τ)*tubeActualHighMask high e L Q ζ FreqMid D E W p *
      Complex.exp (exponent b (frequency σ τ) t x y) *
      Complex.exp (((-(n:ℝ)*θ:ℝ):ℂ)*Complex.I) =
      tubeHighBandPrefactor R q j*
        tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E W σ q η g (tubeFreeEnergyAngle z U V θ)*
        Complex.exp ((((R*q)*tubeHighOscPhase b q η g z U V θ-(n:ℝ)*θ:ℝ):ℂ)*Complex.I)*
        Complex.exp ((tubeHighRadialPhase b R q η g U V:ℂ)*Complex.I):=by
  intro b σ τ X Y x y p
  have hb:0<b:=by dsimp [b,shearB];positivity
  let P:=((σ/q,σ*q),((1/q,gamma b τ t),z))
  let Z:TubeMixData:=((σ/q,σ/η),(z,g))
  have hpP:tubeHighChartP p=P:=tubePhysicalChartPoint_exactP (σ:=σ) (U:=U) (V:=V) (θ:=θ) hg
  have hpZ:tubeHighChartZ p=Z:=by
    simp [p,Z,tubePhysicalChartPoint_eq,tubeHighChartZ]
  have hpX:tubeHighChartX p=X:=by simp [p,X,tubePhysicalChartPoint_eq,tubeHighChartX]
  have hpY:tubeHighChartY p=Y:=by simp [p,Y,tubePhysicalChartPoint_eq,tubeHighChartY]
  have hd0:highTubeCoordinate b P=t-center b τ:=high_tube_coordinate_exact (e:=e) (R:=R) hq hz ht
  have hResid:highResidualExponent b q X Y P=
      exponent b (frequency σ τ) t x y-exponent b (frequency 0 τ) t x y:=
    high_residual_exponent_exact hb hR hq hz ht X Y
  have hExp:exponent b (frequency σ τ) t x y=
      highResidualExponent b q X Y P+exponent b (frequency 0 τ) t x y:=by
    rw [hResid]
    ring
  have hScalar:=tube_high_radial_scalar_exact (e:=e) hR hq hz ht hη hg j
  have hScalar':
      tubeWeight e σ τ t R j *
      (4*(Real.pi:ℂ)*(b:ℂ)*frequency σ τ)^(-2:ℤ) *
      ((4*b*q*z/t:ℝ):ℂ)*(q:ℂ)*((R*q^2:ℝ):ℂ)*((η:ℂ)/coeffC b (frequency σ τ) t)=
        tubeHighBandPrefactor R q j*Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*
          (tubeHighScalarNormalized e j P*tubeMixedReciprocal Z):=hScalar
  have hPhaseExp:
      Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*
        Complex.exp (exponent b (frequency 0 τ) t x y)*
        Complex.exp (((-(n:ℝ)*θ:ℝ):ℂ)*Complex.I)=
      Complex.exp ((((R*q)*tubeHighOscPhase b q η g z U V θ-(n:ℝ)*θ:ℝ):ℂ)*Complex.I)*
        Complex.exp ((tubeHighRadialPhase b R q η g U V:ℂ)*Complex.I):=by
    rw [show exponent b (frequency 0 τ) t x y=
        ((R*q^2*(-alpha b τ t*U-beta b τ t*V+
          gamma b τ t*Real.sqrt U*Real.sqrt V*Real.cos θ):ℝ):ℂ)*Complex.I from
          tube_high_undamped_exponent_exact hb hR hq hz hU hV]
    rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add]
    congr 1
    have hs:=tube_high_phase_split_exact hb hq hz ht hg hsmall (U:=U) (V:=V) (θ:=θ) (R:=R) n
    have hsC:=congrArg (fun u:ℝ=>(u:ℂ)*Complex.I) hs
    push_cast at hsC ⊢
    unfold τ
    linear_combination (norm:=ring) hsC
  have hAmp:tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E W σ q η g
      (tubeFreeEnergyAngle z U V θ)=
      tubeHighScalarNormalized e j P*tubeMixedReciprocal Z*
        χ (t-center b τ)*tubeActualHighMask high e L Q ζ FreqMid D E W p*
          Complex.exp (highResidualExponent b q X Y P):=by
    unfold tubeFixedDressedAmplitude highDressedAmplitude highDressedScalar
    change _=_
    rw [show Fin.append (tubeFixedScale σ q η g) (tubeFreeEnergyAngle z U V θ)=p from rfl,
      hpP,hpZ,hpX,hpY,hd0]
  rw [hScalar',hExp,Complex.exp_add,hAmp]
  calc
    _ = (tubeHighBandPrefactor R q j*
      (tubeHighScalarNormalized e j P*tubeMixedReciprocal Z*χ (t-center b τ)*
        tubeActualHighMask high e L Q ζ FreqMid D E W p*
          Complex.exp (highResidualExponent b q X Y P)))*
      (Complex.exp (((R*q*z:ℝ):ℂ)*Complex.I)*
        Complex.exp (exponent b (frequency 0 τ) t x y)*
        Complex.exp (((-(n:ℝ)*θ:ℝ):ℂ)*Complex.I)):=by ring
    _ = _ :=by rw [hPhaseExp];ring

#print axioms tube_high_band_prefactor_norm
#print axioms tube_high_polar_scale_exact
#print axioms tube_high_undamped_exponent_exact
#print axioms tube_high_phase_split_exact
#print axioms tube_high_radial_phases_unit
#print axioms tube_high_physical_integrand_exact
end Wigner.Opposing.Tube
