module
public import WignerOpposingTubeParametricRadialPairDot
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator

@[expose] public section

/-! The retained finite signed parameter integral is joined to the
actual physical Cartesian Gaussian pair, before taking any norm.
The angular Hilbert projection is applied to the fully integrated
radial kernel. Thus the supremum of the actual signed scalar harmonic
norms, not the integral of pointwise angular norms, is sufficient. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Function
open scoped InnerProductSpace ComplexInnerProductSpace BigOperators ComplexConjugate ENNReal

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

variable {T X Y:Type*}
  [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

def tubePhysicalRadialK {a b c d:ℝ} (A:C(T×(ℝ×ℝ),ℂ)):
    C(T×(TubeEnergyInterval a b×TubeEnergyInterval c d),ℂ):=
  ⟨fun p=>((Real.pi^2*Real.sqrt (p.2.2:ℝ)*Real.sqrt (p.2.1:ℝ):ℝ):ℂ)*
      A (p.1,((p.2.1:ℝ),(p.2.2:ℝ))),by fun_prop⟩

def tubePhysicalRadialW {a b c d:ℝ} (C:C(T×(ℝ×ℝ),ℂ)):
    C(T×(TubeEnergyInterval a b×TubeEnergyInterval c d),ℂ):=
  ⟨fun p=>C (p.1,((p.2.1:ℝ),(p.2.2:ℝ)))*
      (Real.sqrt (p.2.2:ℝ):ℂ)*(Real.sqrt (p.2.1:ℝ):ℂ),by fun_prop⟩

def tubePhysicalBandPair {a b c d:ℝ} (η:Measure T)
    (A C:C(T×(ℝ×ℝ),ℂ)) (f g:TubeE4→ℂ):ℂ:=
  ∫ t,(∫ y in tubeEnergyShell c d,(∫ x in tubeEnergyShell a b,
    A (t,(‖x‖^2,‖y‖^2))*f x*
      Complex.exp (C (t,(‖x‖^2,‖y‖^2))*(⟪x,y⟫_ℝ:ℂ))*conj (g y))) ∂η

theorem tube_physical_band_pair_eq {a b c d:ℝ}
    (ha:0<a) (hc:0<c) (hb:0≤b) (hd:0≤d)
    (η:Measure T) [IsFiniteMeasure η] (A C:C(T×(ℝ×ℝ),ℂ))
    (f g:TubeE4→ℂ) (hf:Continuous f) (hg:Continuous g):
    tubePhysicalBandPair (a:=a) (b:=b) (c:=c) (d:=d) η A C f g=
      ∫ u:TubeEnergyInterval c d,inner ℂ (tubeEnergyAngularWave g hg u)
        (radialOperatorKernel (tubeEnergyMeasure a b)
          (angularParamKernel η (tubePhysicalRadialK A) (tubePhysicalRadialW C))
            (tubeEnergyAngularWave f hf) u) ∂tubeEnergyMeasure c d:=by
  let K:=tubePhysicalRadialK (a:=a) (b:=b) (c:=c) (d:=d) A
  let w:=tubePhysicalRadialW (a:=a) (b:=b) (c:=c) (d:=d) C
  let F:=tubeEnergyAngularWave (a:=a) (b:=b) f hf
  let G:=tubeEnergyAngularWave (a:=c) (b:=d) g hg
  calc
    _ = ∫ t,∫ u:TubeEnergyInterval c d,∫ v:TubeEnergyInterval a b,
        K (t,(v,u))*inner ℂ (G u) (angularExponentialOperator (w (t,(v,u))) (F v))
        ∂tubeEnergyMeasure a b ∂tubeEnergyMeasure c d ∂η:=by
      unfold tubePhysicalBandPair
      apply integral_congr_ae
      filter_upwards with t
      simpa only [K,w,F,G,tubePhysicalRadialK,tubePhysicalRadialW,
        ContinuousMap.coe_mk,ContinuousMap.curry_apply] using
          tube_cartesian_gaussian_shell_pair ha hc hb hd f g hf hg (A.curry t) (C.curry t)
    _ = _ :=tube_parametric_radial_inner_pair η (tubeEnergyMeasure a b)
      (tubeEnergyMeasure c d) K w F G

theorem tube_continuous_pair_cauchy_schwarz (ν:Measure Y) [IsFiniteMeasure ν]
    (F G:C(Y,TubeAngularL2)):
    ‖∫ y,inner ℂ (G y) (F y) ∂ν‖≤
      Real.sqrt (∫ y,‖G y‖^2 ∂ν)*Real.sqrt (∫ y,‖F y‖^2 ∂ν):=by
  have hi:Integrable (fun y=>‖G y‖*‖F y‖) ν:=
    ((G.continuous.norm).mul F.continuous.norm).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI:Integrable (fun y=>‖inner ℂ (G y) (F y)‖) ν:=
    (continuous_inner.comp (G.continuous.prodMk F.continuous)).norm.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hG:MemLp (fun y=>‖G y‖) (ENNReal.ofReal 2) ν:=
    G.continuous.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hF:MemLp (fun y=>‖F y‖) (ENNReal.ofReal 2) ν:=
    F.continuous.norm.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ y,‖inner ℂ (G y) (F y)‖ ∂ν:=norm_integral_le_integral_norm _
    _ ≤ ∫ y,‖G y‖*‖F y‖ ∂ν:=integral_mono hI hi (fun y=>norm_inner_le_norm _ _)
    _ ≤ _ :=by
      have h:=integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
        (Filter.Eventually.of_forall fun y=>norm_nonneg (G y))
        (Filter.Eventually.of_forall fun y=>norm_nonneg (F y)) hG hF
      simpa only [Real.rpow_two,Real.sqrt_eq_rpow] using h

/-- Physical operator-form bound for the actual complete signed finite
band, on continuous test functions. The two original Cartesian shell
norms appear; there is no omitted normalization or angular multiplicity.
The sole remaining analysis is the scalar radial estimate uniformly in
n under the same exact weights, which is the actual caustic obligation. -/
theorem tube_physical_band_scalar_to_full {a b c d:ℝ}
    (ha:0<a) (hc:0<c) (hb:0≤b) (hd:0≤d)
    (η:Measure T) [IsFiniteMeasure η] (A C:C(T×(ℝ×ℝ),ℂ))
    {M:ℝ} (hM:0≤M)
    (hScalar:∀n:ℕ,radialScalarEstimate (tubeEnergyMeasure a b) (tubeEnergyMeasure c d)
        (angularParamScalarKernel η n (tubePhysicalRadialK A) (tubePhysicalRadialW C)) M)
    (f g:TubeE4→ℂ) (hf:Continuous f) (hg:Continuous g):
    ‖tubePhysicalBandPair (a:=a) (b:=b) (c:=c) (d:=d) η A C f g‖≤
      M*Real.sqrt (∫ x in tubeEnergyShell a b,‖f x‖^2)*
        Real.sqrt (∫ y in tubeEnergyShell c d,‖g y‖^2):=by
  let F:=tubeEnergyAngularWave (a:=a) (b:=b) f hf
  let G:=tubeEnergyAngularWave (a:=c) (b:=d) g hg
  let H:C(TubeEnergyInterval c d,TubeAngularL2):=radialOperatorKernel (tubeEnergyMeasure a b)
    (angularParamKernel η (tubePhysicalRadialK (a:=a) (b:=b) (c:=c) (d:=d) A)
      (tubePhysicalRadialW (a:=a) (b:=b) (c:=c) (d:=d) C)) F
  have hH:=integratedAngularRadial_full_bound (tubeEnergyMeasure a b)
    (tubeEnergyMeasure c d) η _ _ hM hScalar F
  have hfI:IntegrableOn (fun x=>‖f x‖^2) (tubeEnergyShell a b):=
    (show Continuous (fun x=>‖f x‖^2) from by fun_prop).continuousOn.integrableOn_compact
      (tubeEnergyShell_compact hb)
  have hgI:IntegrableOn (fun y=>‖g y‖^2) (tubeEnergyShell c d):=
    (show Continuous (fun y=>‖g y‖^2) from by fun_prop).continuousOn.integrableOn_compact
      (tubeEnergyShell_compact hd)
  have hfN:=tubeEnergyAngularWave_norm_sq ha f hf hfI
  have hgN:=tubeEnergyAngularWave_norm_sq hc g hg hgI
  rw [tube_physical_band_pair_eq ha hc hb hd η A C f g hf hg]
  change ‖∫ y,inner ℂ (G y) (H y) ∂tubeEnergyMeasure c d‖≤_
  have hf0:0≤∫ x,‖F x‖^2 ∂tubeEnergyMeasure a b:=
    integral_nonneg (fun x=>sq_nonneg _)
  have hG0:0≤Real.sqrt (∫ y,‖G y‖^2 ∂tubeEnergyMeasure c d):=Real.sqrt_nonneg _
  calc
    _ ≤ Real.sqrt (∫ y,‖G y‖^2 ∂tubeEnergyMeasure c d)*
        Real.sqrt (∫ y,‖H y‖^2 ∂tubeEnergyMeasure c d):=
      tube_continuous_pair_cauchy_schwarz _ H G
    _ ≤ Real.sqrt (∫ y,‖G y‖^2 ∂tubeEnergyMeasure c d)*
        Real.sqrt (M^2*(∫ x,‖F x‖^2 ∂tubeEnergyMeasure a b)):=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) hG0
    _ = _ :=by
      rw [Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq hM, hfN, hgN] <;> ring

#print axioms tube_physical_band_pair_eq
#print axioms tube_continuous_pair_cauchy_schwarz
#print axioms tube_physical_band_scalar_to_full
end Wigner.Opposing.Tube
