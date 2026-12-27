module
public import WignerOpposingTubeSignedRadialPulloutDot
public import WignerOpposingTubeAngularRadialNormalizationDot
public import WignerOpposingTubeNonstatPhysicalDetuneDot

@[expose] public section

/-! # Literal high/intermediate scalar harmonic phase factorization

The physical Cartier kernel uses input V and output U. We retain
the actual η Jacobian, the full complex mixed coefficient, and the
exact probability-sphere/energy Jacobian. A harmonic projection of
degree l has Fourier index l+1. The common unnormalized-circle
factor is π, not 2π² and not an angular multiplicity. -/
noncomputable section
namespace Wigner.Opposing.Tube
open Real Complex MeasureTheory Set
open scoped BigOperators ComplexConjugate ContDiff Interval Topology

def tubeHighCartesianBandCoeff (high : Bool) (e L Q : ℝ) (j : ℕ)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (R q η g z t U V : ℝ) : ℂ :=
  let b := shearB e
  let σ := 1/R
  let τ := q*z
  let S := R*q^2
  tubeWeight e σ τ t R j *
    (4*(Real.pi:ℂ)*(b:ℂ)*frequency σ τ)^(-2:ℤ) *
    ((4*b*q*z/t:ℝ):ℂ)*(q:ℂ)*(η:ℂ)*(S:ℂ)^2 *
    χ (t-center b τ) *
    tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1)
      (tubePhysicalChartPoint σ q η g z U V 0) *
    Complex.exp (-coeffA b (frequency σ τ) t*((S*U:ℝ):ℂ) -
      coeffB b (frequency σ τ) t*((S*V:ℝ):ℂ))

def tubeHighCartesianBandCross (e R q z t : ℝ) : ℂ :=
  ((R*q^2:ℝ):ℂ)*coeffC (shearB e) (frequency (1/R) (q*z)) t

theorem tubeHighCartesianBandCross_ne_dot {e R q z t : ℝ}
    (hR : 0<R) (hq : 0<q) (hz : 0<z) :
    tubeHighCartesianBandCross e R q z t≠0 := by
  have hσ : 0<1/R := by positivity
  have hτ : 0<q*z := by positivity
  have hb : 0<shearB e := by unfold shearB; positivity
  have hS : 0<R*q^2 := by positivity
  have hN :
      ( ((1/R:ℝ):ℂ)^2+2*Complex.I*((1/R:ℝ):ℂ)*((q*z:ℝ):ℂ)+
        2*((q*z:ℝ):ℂ)*(gamma (shearB e) (q*z) t:ℂ))≠0 := by
    intro h
    have hi := congrArg Complex.im h
    simp [pow_two,Complex.add_im,Complex.mul_im,Complex.mul_re] at hi
    exact hi.elim hR.ne' (fun h => h.elim hq.ne' hz.ne')
  unfold tubeHighCartesianBandCross
  apply mul_ne_zero (Complex.ofReal_ne_zero.mpr hS.ne')
  rw [mixed_detuning_exact hb.ne' hτ.ne']
  apply div_ne_zero (neg_ne_zero.mpr hN)
  apply mul_ne_zero (by norm_num)
  intro h
  have hi := congrArg Complex.im h
  simp [frequency] at hi
  exact hi.elim hq.ne' hz.ne'

/-- The retained temporal, detuning, frequency and D/E masks are
independent of the polar angle when W is identically one. -/
theorem tubeHighMask_angle_independent_dot (high : Bool) (e L Q : ℝ)
    (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ)
    (σ q η g z U V θ : ℝ) :
    tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1)
      (tubePhysicalChartPoint σ q η g z U V θ)=
    tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1)
      (tubePhysicalChartPoint σ q η g z U V 0) := by
  unfold tubeActualHighMask tubeHighTemporalRetained tubeHighDetuneRetained
    tubeHighFrequencyRetained tubeHighDetuneUnit tubeHighChartP
  simp [tubePhysicalChartPoint_eq]

/-- At a retained positive physical point, before θ integration, the
literal scaled Cartesian coefficient divided by its actual cross
coefficient is exactly the SOURCE050 scalar Fourier integrand.
The polar Gaussian residual is the real physical amplitude there. -/
theorem tubeHighCartesian_mode_integrand_dot (high : Bool) (e L Q : ℝ)
    (j n : ℕ) {R q z t η g U V θ : ℝ}
    (hR : 0<R) (hq : 0<q) (hz : 0<z) (ht : 0<t) (hη : 0<η)
    (hU : 0≤U) (hV : 0≤V) (hg : gamma (shearB e) (q*z) t=η*g)
    (hsmall : 0<1-shearB e*(η*g)^2)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ) :
    (tubeHighCartesianBandCoeff high e L Q j χ ζ FreqMid D E R q η g z t U V /
      tubeHighCartesianBandCross e R q z t) *
      angularComplexPhase n
        (tubeHighCartesianBandCross e R q z t*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)) θ =
      tubeHighBandPrefactor R q j *
        tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1)
          (1/R) q η g (tubeFreeEnergyAngle z U V θ) *
        Complex.exp ((((R*q)*tubeHighOscPhase (shearB e) q η g z U V θ-
          (n:ℝ)*θ:ℝ):ℂ)*Complex.I) *
        Complex.exp ((tubeHighRadialPhase (shearB e) R q η g U V:ℂ)*Complex.I) := by
  let b:=shearB e
  let σ:=1/R
  let τ:=q*z
  let S:=R*q^2
  let X:=polarX (Real.sqrt U)
  let Y:=polarY (Real.sqrt V) θ
  let x:=fun i:Fin 4=>q*Real.sqrt R*X i
  let y:=fun i:Fin 4=>q*Real.sqrt R*Y i
  have hS : (S:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (by positivity : 0<S).ne'
  have hcross:=tubeHighCartesianBandCross_ne_dot (e:=e) (t:=t) hR hq hz
  have hC : coeffC b (frequency σ τ) t≠0 := by
    intro h
    apply hcross
    change (S:ℂ)*coeffC b (frequency σ τ) t=0
    rw [h,mul_zero]
  obtain ⟨hx,hy,hxy⟩:=tube_high_polar_scale_exact hR.le hU hV q θ
  have hx' : squareNorm x=S*U := hx
  have hy' : squareNorm y=S*V := hy
  have hxy' : scalarProd x y=S*Real.sqrt U*Real.sqrt V*Real.cos θ := hxy
  have hE : exponent b (frequency σ τ) t x y =
      -coeffA b (frequency σ τ) t*((S*U:ℝ):ℂ) -
      coeffB b (frequency σ τ) t*((S*V:ℝ):ℂ) +
      ((S:ℂ)*coeffC b (frequency σ τ) t*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ))*
        (Real.cos θ:ℂ) := by
    unfold exponent
    rw [hx',hy',hxy']
    push_cast
    ring
  have hmask:=tubeHighMask_angle_independent_dot high e L Q ζ FreqMid D E σ q η g z U V θ
  have hFac:=tube_high_physical_integrand_exact high e L Q j n (θ:=θ) hR hq hz ht hη hU hV hg hsmall
    χ ζ FreqMid D E (fun _=>1)
  calc
    _ =
      tubeWeight e σ τ t R j *
        (4*(Real.pi:ℂ)*(b:ℂ)*frequency σ τ)^(-2:ℤ) *
        ((4*b*q*z/t:ℝ):ℂ)*(q:ℂ)*(S:ℂ)*
        ((η:ℂ)/coeffC b (frequency σ τ) t) *
        χ (t-center b τ) *
        tubeActualHighMask high e L Q ζ FreqMid D E (fun _=>1)
          (tubePhysicalChartPoint σ q η g z U V θ) *
        Complex.exp (exponent b (frequency σ τ) t x y) *
        Complex.exp (((-(n:ℝ)*θ:ℝ):ℂ)*Complex.I) := by
      unfold tubeHighCartesianBandCoeff tubeHighCartesianBandCross angularComplexPhase
      change _=_
      rw [hmask,hE,Complex.exp_add]
      dsimp only [b,σ,τ,S] at hC hS ⊢
      field_simp [hC,hS] <;> ring
    _ = _ := by simpa only [b,σ,τ,S,X,Y,x,y] using hFac

/-- The physical scalar harmonic density at positive energies is
π times the literal SOURCE050 integrand integrated on the entire
circle. In particular no 2π or multiplicity is left unaccounted. -/
theorem tubeHighPhysicalRadialDensity_exact_dot (high : Bool) (e L Q : ℝ)
    (j l : ℕ) {R q z t η g U V : ℝ}
    (hR : 0<R) (hq : 0<q) (hz : 0<z) (ht : 0<t) (hη : 0<η)
    (hU : 0<U) (hV : 0<V) (hg : gamma (shearB e) (q*z) t=η*g)
    (hsmall : 0<1-shearB e*(η*g)^2)
    (χ : ℝ→ℂ) (ζ FreqMid : ℝ→ℝ) (D E : ℝ×ℝ→ℝ) :
    ((Real.pi:ℂ)^2*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)*
      tubeHighCartesianBandCoeff high e L Q j χ ζ FreqMid D E R q η g z t U V) *
      angularExponentialEigenvalue l
        (tubeHighCartesianBandCross e R q z t*(Real.sqrt V:ℂ)*(Real.sqrt U:ℂ)) =
      (Real.pi:ℂ)*tubeHighBandPrefactor R q j*
        Complex.exp ((tubeHighRadialPhase (shearB e) R q η g U V:ℂ)*Complex.I) *
        (∫ θ in 0..2*Real.pi,
          tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1)
            (1/R) q η g (tubeFreeEnergyAngle z U V θ) *
          Complex.exp ((((R*q)*tubeHighOscPhase (shearB e) q η g z U V θ-
             ((l+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I)) := by
  let C:=tubeHighCartesianBandCross e R q z t
  let A:=tubeHighCartesianBandCoeff high e L Q j χ ζ FreqMid D E R q η g z t U V
  have hC : C≠0:=tubeHighCartesianBandCross_ne_dot hR hq hz
  have hπ:(Real.pi:ℂ)≠0:=Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let W:=C*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)
  have hW : C*(Real.sqrt V:ℂ)*(Real.sqrt U:ℂ)=W := by dsimp [W];ring
  have hProb:=probability_radial_harmonic_factor hU hV hC l
  change (Real.pi:ℂ)^2*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)*angularExponentialEigenvalue l W=
    2*(Real.pi:ℂ)^2*angularBessel (l+1) W/C at hProb
  rw [angularBessel_full_complex_mean] at hProb
  have hScalar :
      (Real.pi:ℂ)^2*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)*angularExponentialEigenvalue l W =
        (Real.pi:ℂ)/C*(∫ θ in 0..2*Real.pi,angularComplexPhase (l+1) W θ) := by
    rw [hProb]
    field_simp [hπ,hC] <;> ring
  let B:=fun θ=>tubeFixedDressedAmplitude high e L Q j χ ζ FreqMid D E (fun _=>1)
    (1/R) q η g (tubeFreeEnergyAngle z U V θ)
  let Φ:=fun θ=>Complex.exp ((((R*q)*tubeHighOscPhase (shearB e) q η g z U V θ-
    ((l+1:ℕ):ℝ)*θ:ℝ):ℂ)*Complex.I)
  let r:=Complex.exp ((tubeHighRadialPhase (shearB e) R q η g U V:ℂ)*Complex.I)
  have hθ (θ:ℝ) : (A/C)*angularComplexPhase (l+1) W θ=
      tubeHighBandPrefactor R q j*B θ*Φ θ*r :=
    tubeHighCartesian_mode_integrand_dot high e L Q j (l+1) hR hq hz ht hη hU.le hV.le
      hg hsmall χ ζ FreqMid D E
  change ((Real.pi:ℂ)^2*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)*A)*
    angularExponentialEigenvalue l (C*(Real.sqrt V:ℂ)*(Real.sqrt U:ℂ)) =
      (Real.pi:ℂ)*tubeHighBandPrefactor R q j*r*
        (∫ θ in 0..2*Real.pi,B θ*Φ θ)
  rw [hW]
  calc
    _ = A*((Real.pi:ℂ)^2*(Real.sqrt U:ℂ)*(Real.sqrt V:ℂ)*angularExponentialEigenvalue l W) := by ring
    _ = (Real.pi:ℂ)*((A/C)*(∫ θ in 0..2*Real.pi,angularComplexPhase (l+1) W θ)) := by rw [hScalar];ring
    _ = (Real.pi:ℂ)*(∫ θ in 0..2*Real.pi,(A/C)*angularComplexPhase (l+1) W θ) := by
      rw [intervalIntegral.integral_const_mul]
    _ = (Real.pi:ℂ)*(∫ θ in 0..2*Real.pi,tubeHighBandPrefactor R q j*B θ*Φ θ*r) := by
      simp_rw [hθ]
    _ = _ := by
      have he (θ:ℝ) : tubeHighBandPrefactor R q j*B θ*Φ θ*r=
          (tubeHighBandPrefactor R q j*r)*(B θ*Φ θ) := by ring
      simp_rw [he,intervalIntegral.integral_const_mul]
      ring

/-- The exact prefactor outside the already λ-normalized oscillatory
scalar Packet. q=1 gives the intermediate range and P=1 there. -/
def tubeHighBandOutsideDot (R q:ℝ) (j:ℕ):ℂ :=
  (Real.pi:ℂ)*tubeHighBandPrefactor R q j/((R*q:ℝ):ℂ)

theorem tubeHighBandOutside_norm_dot {R q:ℝ} (hR:0<R) (hq:0<q) (j:ℕ) :
    ‖tubeHighBandOutsideDot R q j‖=Real.pi*(q^((j:ℝ)/2)/q^2) := by
  unfold tubeHighBandOutsideDot
  rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    tube_high_band_prefactor_norm hR hq,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (mul_pos hR hq)]
  field_simp [(mul_pos hR hq).ne',hq.ne'] <;> ring

def tubeHighInputRadialPhaseDot (b R q η g:ℝ) {a c:ℝ} :
    C(TubeEnergyInterval a c,ℂ) :=
  ⟨fun v=>Complex.exp (((-(R*q^2)*tubeBandBetaInf b (η*g)*(v:ℝ):ℝ):ℂ)*Complex.I),
    by fun_prop⟩

def tubeHighOutputRadialPhaseDot (b R q η g:ℝ) {a c:ℝ} :
    C(TubeEnergyInterval a c,ℂ) :=
  ⟨fun u=>Complex.exp (((-(R*q^2)*tubeBandAlphaInf b (η*g)*(u:ℝ):ℝ):ℂ)*Complex.I),
    by fun_prop⟩

theorem tubeHighInputRadialPhase_norm_dot (b R q η g:ℝ) {a c:ℝ} (v:TubeEnergyInterval a c):
    ‖tubeHighInputRadialPhaseDot b R q η g v‖=1 :=
  (tube_high_radial_phases_unit b R q η g 0 v).2.2

theorem tubeHighOutputRadialPhase_norm_dot (b R q η g:ℝ) {a c:ℝ} (u:TubeEnergyInterval a c):
    ‖tubeHighOutputRadialPhaseDot b R q η g u‖=1 :=
  (tube_high_radial_phases_unit b R q η g u 0).2.1

theorem tubeHighFixedGUnitary_bound_dot (b R q η g:ℝ) (j:ℕ) {a b₀ c d:ℝ}
    (K:C(TubeEnergyInterval a b₀×TubeEnergyInterval c d,ℂ)) {M:ℝ}
    (hK:radialScalarEstimate (tubeEnergyMeasure a b₀) (tubeEnergyMeasure c d) K M) :
    radialScalarEstimate (tubeEnergyMeasure a b₀) (tubeEnergyMeasure c d)
      (tubeRadialUnitaryKernelDot (tubeHighBandOutsideDot R q j)
        (tubeHighInputRadialPhaseDot b R q η g)
        (tubeHighOutputRadialPhaseDot b R q η g) K) (‖tubeHighBandOutsideDot R q j‖*M) :=
  tubeRadialUnitaryKernel_bound_dot _ _ _ _ _
    (tubeHighInputRadialPhase_norm_dot b R q η g)
    (tubeHighOutputRadialPhase_norm_dot b R q η g) K hK

#print axioms tubeHighCartesianBandCross_ne_dot
#print axioms tubeHighMask_angle_independent_dot
#print axioms tubeHighCartesian_mode_integrand_dot
#print axioms tubeHighPhysicalRadialDensity_exact_dot
#print axioms tubeHighBandOutside_norm_dot
#print axioms tubeHighInputRadialPhase_norm_dot
#print axioms tubeHighOutputRadialPhase_norm_dot
#print axioms tubeHighFixedGUnitary_bound_dot
end Wigner.Opposing.Tube
end
