module
public import WignerOpposingTubePhysicalBandPairDot
public import WignerOpposingTubeHighPhysicalPhaseDot

@[expose] public section

/-! # Fixed-parameter radial phase removal and signed parameter pairing

The norm bound is on the actual continuous radial scalar operator.
Multiplication by each fixed-parameter radial phase preserves the
energy L² norm. The integration over the signed parameter is performed
on the full scalar pairing first; the norm triangle is used only after
the fixed-parameter oscillatory kernel estimate. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Complex
open scoped ComplexConjugate InnerProductSpace ComplexInnerProductSpace ENNReal Topology

section Radial
variable {X Y T : Type*}
  [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]
  [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]

def tubeRadialTestNormDot (μ : Measure X) (f : C(X,ℂ)) : ℝ :=
  Real.sqrt (∫ x,‖f x‖^2 ∂μ)

theorem tubeRadialTestNorm_nonneg_dot (μ : Measure X) (f : C(X,ℂ)) :
    0≤tubeRadialTestNormDot μ f := Real.sqrt_nonneg _

def tubeRadialSignedPairDot (μ : Measure X) (ν : Measure Y)
    (K : C(X×Y,ℂ)) (f : C(X,ℂ)) (h : C(Y,ℂ)) : ℂ :=
  ∫ y,∫ x,K (x,y)*f x*conj (h y) ∂μ ∂ν

theorem tubeRadialSignedPair_apply_dot (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) (K : C(X×Y,ℂ)) (f : C(X,ℂ)) (h : C(Y,ℂ)) :
    tubeRadialSignedPairDot μ ν K f h =
      ∫ y,radialVectorKernel μ K f y*conj (h y) ∂ν := by
  unfold tubeRadialSignedPairDot
  apply integral_congr_ae
  filter_upwards with y
  rw [radialVectorKernel_apply,←integral_mul_const]
  rfl

theorem tubeRadialSignedPair_bound_dot (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] (K : C(X×Y,ℂ))
    {M : ℝ} (hM : 0≤M) (hK : radialScalarEstimate μ ν K M)
    (f : C(X,ℂ)) (h : C(Y,ℂ)) :
    ‖tubeRadialSignedPairDot μ ν K f h‖≤
      M*tubeRadialTestNormDot μ f*tubeRadialTestNormDot ν h := by
  let v := radialVectorKernel μ K f
  have hv : MemLp (fun y=>‖v y‖) (ENNReal.ofReal 2) ν :=
    v.continuous.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hh : MemLp (fun y=>‖h y‖) (ENNReal.ofReal 2) ν :=
    h.continuous.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hL : Real.sqrt (∫ y,‖v y‖^2 ∂ν)≤M*Real.sqrt (∫ x,‖f x‖^2 ∂μ) := by
    have hn := Real.sqrt_le_sqrt (hK f)
    simpa only [v,Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM] using hn
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun y=>norm_nonneg (v y))
    (Filter.Eventually.of_forall fun y=>norm_nonneg (h y)) hv hh
  rw [tubeRadialSignedPair_apply_dot]
  change ‖∫ y,v y*conj (h y) ∂ν‖≤_
  calc
    _≤∫ y,‖v y*conj (h y)‖ ∂ν := norm_integral_le_integral_norm _
    _ = ∫ y,‖v y‖*‖h y‖ ∂ν := by simp only [norm_mul,Complex.norm_conj]
    _≤Real.sqrt (∫ y,‖v y‖^2 ∂ν)*Real.sqrt (∫ y,‖h y‖^2 ∂ν) := by
      simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using hCS
    _≤_ := mul_le_mul_of_nonneg_right hL (Real.sqrt_nonneg _)

/-- A signed continuous scalar pair bound implies the actual existing
radial scalar operator estimate, with exactly the same constant. -/
theorem tubeRadialScalarEstimate_of_pair_dot (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] (K : C(X×Y,ℂ))
    {M : ℝ} (hM : 0≤M)
    (hb : ∀ f : C(X,ℂ),∀ h : C(Y,ℂ),
      ‖tubeRadialSignedPairDot μ ν K f h‖≤
      M*tubeRadialTestNormDot μ f*tubeRadialTestNormDot ν h) :
    radialScalarEstimate μ ν K M := by
  intro f
  let v := radialVectorKernel μ K f
  let a : ℝ := ∫ x,‖f x‖^2 ∂μ
  let b : ℝ := ∫ y,‖v y‖^2 ∂ν
  have ha : 0≤a := integral_nonneg (fun x=>sq_nonneg _)
  have hb0 : 0≤b := integral_nonneg (fun y=>sq_nonneg _)
  have he : tubeRadialSignedPairDot μ ν K f v=(b:ℂ) := by
    rw [tubeRadialSignedPair_apply_dot]
    change (∫ y,v y*conj (v y) ∂ν)=_
    simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq]
    exact integral_complex_ofReal
  have h := hb f v
  rw [he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb0] at h
  change b≤M*Real.sqrt a*Real.sqrt b at h
  change b≤M^2*a
  by_cases hbz : b=0
  · rw [hbz];exact mul_nonneg (sq_nonneg M) ha
  · have hbpos : 0<b := lt_of_le_of_ne hb0 (Ne.symm hbz)
    have hs : 0<Real.sqrt b := Real.sqrt_pos.2 hbpos
    have hB : Real.sqrt b≤M*Real.sqrt a := by
      apply le_of_mul_le_mul_right _ hs
      rwa [←pow_two,Real.sq_sqrt hb0]
    have hSq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hB 2
    simpa only [mul_pow,Real.sq_sqrt hb0,Real.sq_sqrt ha] using hSq

/-- Complex multiplier factorization on the actual scalar radial
kernel, for arbitrary continuous unit modulus left/right factors. -/
def tubeRadialUnitaryKernelDot (c : ℂ) (Li : C(X,ℂ)) (Lo : C(Y,ℂ))
    (K : C(X×Y,ℂ)) : C(X×Y,ℂ) :=
  ⟨fun z=>c*Lo z.2*Li z.1*K z,by fun_prop⟩

theorem tubeRadialUnitaryKernel_apply_dot (μ : Measure X) [IsFiniteMeasure μ]
    (c : ℂ) (Li : C(X,ℂ)) (Lo : C(Y,ℂ))
    (K : C(X×Y,ℂ)) (f : C(X,ℂ)) (y : Y) :
    radialVectorKernel μ (tubeRadialUnitaryKernelDot c Li Lo K) f y =
      (c*Lo y)*radialVectorKernel μ K (Li*f) y := by
  rw [radialVectorKernel_apply,radialVectorKernel_apply,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp [tubeRadialUnitaryKernelDot,smul_eq_mul]
  ring

theorem tubeRadialUnitaryKernel_bound_dot (μ : Measure X) [IsFiniteMeasure μ]
    (ν : Measure Y) [IsFiniteMeasure ν] (c : ℂ)
    (Li : C(X,ℂ)) (Lo : C(Y,ℂ)) (hLi : ∀x,‖Li x‖=1) (hLo : ∀y,‖Lo y‖=1)
    (K : C(X×Y,ℂ)) {M : ℝ}
    (hK : radialScalarEstimate μ ν K M) :
    radialScalarEstimate μ ν (tubeRadialUnitaryKernelDot c Li Lo K) (‖c‖*M) := by
  intro f
  have hi : ∀x,‖(Li*f) x‖=‖f x‖ := by
    intro x
    change ‖Li x*f x‖=_
    rw [norm_mul,hLi,one_mul]
  calc
    _ = ‖c‖^2*(∫ y,‖radialVectorKernel μ K (Li*f) y‖^2 ∂ν) := by
      simp_rw [tubeRadialUnitaryKernel_apply_dot,norm_mul,hLo,mul_one,mul_pow]
      exact integral_const_mul _ _
    _≤‖c‖^2*(M^2*(∫ x,‖(Li*f) x‖^2 ∂μ)) :=
      mul_le_mul_of_nonneg_left (hK (Li*f)) (sq_nonneg _)
    _ = _ := by simp_rw [hi,mul_pow];ring

def tubeSignedRadialKernelDot (η : Measure T) (K : C(T×(X×Y),ℂ)) : C(X×Y,ℂ) :=
  ∫ t,K.curry t ∂η

theorem tubeSignedRadialKernel_apply_dot (η : Measure T) [IsFiniteMeasure η]
    (K : C(T×(X×Y),ℂ)) (x : X) (y : Y) :
    tubeSignedRadialKernelDot η K (x,y)=∫ t,K (t,(x,y)) ∂η := by
  have hA : Integrable (fun t=>K.curry t) η :=
    K.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L : C(X×Y,ℂ)→L[ℂ]ℂ := ContinuousMap.evalCLM ℂ (x,y)
  exact (L.integral_comp_comm hA).symm

theorem tubeSignedRadialPair_fubini_dot (η : Measure T) [IsFiniteMeasure η]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (K : C(T×(X×Y),ℂ)) (f : C(X,ℂ)) (h : C(Y,ℂ)) :
    tubeRadialSignedPairDot μ ν (tubeSignedRadialKernelDot η K) f h =
      ∫ t,tubeRadialSignedPairDot μ ν (K.curry t) f h ∂η := by
  let F : C(T×(X×Y),ℂ) :=
    ⟨fun p=>K p*f p.2.1*conj (h p.2.2),by fun_prop⟩
  unfold tubeRadialSignedPairDot
  calc
    _ = ∫ y,∫ x,∫ t,F (t,(x,y)) ∂η ∂μ ∂ν := by
      apply integral_congr_ae
      filter_upwards with y
      apply integral_congr_ae
      filter_upwards with x
      rw [tubeSignedRadialKernel_apply_dot,←integral_mul_const,←integral_mul_const]
      rfl
    _ = ∫ t,∫ y,∫ x,F (t,(x,y)) ∂μ ∂ν ∂η :=
      (tube_compact_triple_cycle η μ ν F).symm
    _ = _ := rfl

/-- The parameter measure is the ordinary positive measure on the
signed g set (not an absolute-value replacement of the kernel).
All signed oscillatory z and θ integration belongs to K.curry g.
The only triangle is now the outer g integral, with its finite mass. -/
theorem tubeSignedRadialKernel_bound_dot (η : Measure T) [IsFiniteMeasure η]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]
    (K : C(T×(X×Y),ℂ)) {M : ℝ} (hM : 0≤M)
    (hK : ∀t,radialScalarEstimate μ ν (K.curry t) M) :
    radialScalarEstimate μ ν (tubeSignedRadialKernelDot η K) ((η Set.univ).toReal*M) := by
  apply tubeRadialScalarEstimate_of_pair_dot μ ν _ (by positivity)
  intro f h
  let F : C(T×(X×Y),ℂ) :=
    ⟨fun p=>K p*f p.2.1*conj (h p.2.2),by fun_prop⟩
  have hMap : Continuous (fun p:(T×Y)×X=>(p.1.1,(p.2,p.1.2))) := by fun_prop
  have hF : Continuous (Function.uncurry (fun p:T×Y=>fun x:X=>F (p.1,(x,p.2)))) :=
    F.continuous.comp hMap
  have hI : Continuous (Function.uncurry (fun t:T=>fun y:Y=>∫ x,F (t,(x,y)) ∂μ)) :=
    tube_compact_integral_continuous (A:=T×Y) (B:=X) μ _ hF
  have hT : Continuous (fun t:T=>tubeRadialSignedPairDot μ ν (K.curry t) f h) := by
    change Continuous (fun t:T=>∫ y,∫ x,F (t,(x,y)) ∂μ ∂ν)
    exact tube_compact_integral_continuous (A:=T) (B:=Y) ν _ hI
  let D:=M*tubeRadialTestNormDot μ f*tubeRadialTestNormDot ν h
  have hInt : Integrable (fun t=>‖tubeRadialSignedPairDot μ ν (K.curry t) f h‖) η :=
    hT.norm.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [tubeSignedRadialPair_fubini_dot]
  calc
    _≤ ∫ t,‖tubeRadialSignedPairDot μ ν (K.curry t) f h‖ ∂η :=
      norm_integral_le_integral_norm _
    _≤ ∫ _ : T,D ∂η := by
      apply integral_mono hInt (integrable_const _)
      intro t
      exact tubeRadialSignedPair_bound_dot μ ν (K.curry t) hM (hK t) f h
    _ = _ := by simp [integral_const,Measure.real,D,smul_eq_mul,mul_assoc]

end Radial

#print axioms tubeRadialSignedPair_apply_dot
#print axioms tubeRadialSignedPair_bound_dot
#print axioms tubeRadialScalarEstimate_of_pair_dot
#print axioms tubeRadialUnitaryKernel_apply_dot
#print axioms tubeRadialUnitaryKernel_bound_dot
#print axioms tubeSignedRadialKernel_apply_dot
#print axioms tubeSignedRadialPair_fubini_dot
#print axioms tubeSignedRadialKernel_bound_dot
end Wigner.Opposing.Tube
end
