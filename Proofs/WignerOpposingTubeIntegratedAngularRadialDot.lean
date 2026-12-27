module
public import WignerOpposingTubeFiniteRadialAngularDot
public import WignerOpposingTubeAngularStrongResolutionDot

@[expose] public section

/-! Exact integrated angular spectral reduction. Strong resolution of
identity avoids a second global kernel polynomial approximation:
project the fully signed parameter integral first, apply true scalar
radial estimates, and take the strong orthogonal limit. No absolute
angular norm is inserted before a frequency integral. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Filter Set
open scoped BigOperators Topology ComplexInnerProductSpace

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

theorem angular_projection_exp_left (n:ℕ) (w:ℂ) (f:TubeAngularL2):
    angularZonalProj n (angularExponentialOperator w f)=
      angularExponentialEigenvalue n w • angularZonalProj n f := by
  classical
  let H:=fun N:ℕ=>∑ m∈Finset.range N,angularExponentialEigenvalue m w • angularZonalProj m f
  have ht:Tendsto (fun N=>angularZonalProj n (H N)) atTop
      (𝓝 (angularZonalProj n (angularExponentialOperator w f))) :=
    ((angularZonalProj n).continuous.tendsto _).comp (angularExponentialOperator_spectral_tendsto w f)
  have he:(fun N:ℕ=>angularZonalProj n (H N))=ᶠ[atTop]
      (fun _=>angularExponentialEigenvalue n w • angularZonalProj n f) := by
    filter_upwards [eventually_gt_atTop n] with N hn
    unfold H
    rw [map_sum]
    simp_rw [map_smul]
    rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr hn)]
    · rw [angularZonalProj_idempotent]
    · intro m hm hmn
      have hz:=congrArg (fun A:TubeAngularL2→L[ℂ]TubeAngularL2=>A f)
        (angularZonalProj_comp n m)
      have hzero:angularZonalProj n (angularZonalProj m f)=0:=by simpa [Ne.symm hmn] using hz
      rw [hzero,smul_zero]
  have hc:Tendsto (fun N=>angularZonalProj n (H N)) atTop
      (𝓝 (angularExponentialEigenvalue n w • angularZonalProj n f)):=
    tendsto_const_nhds.congr' he.symm
  exact tendsto_nhds_unique ht hc

theorem angularExponentialKernel_continuous :
    Continuous angularExponentialKernel := by
  let Q:C(ℂ×(TubeSphere×TubeSphere),ℂ):=
    ⟨fun p=>Complex.exp (p.1*angularDotKernel p.2),by fun_prop⟩
  have he:(angularExponentialKernel:ℂ→Kernel TubeSphere)=Q.curry:=by
    funext w
    ext xy
    rfl
  rw [he]
  exact Q.curry.continuous

theorem angularExponentialOperator_continuous :
    Continuous angularExponentialOperator :=
  angularKernelOperatorCLM.continuous.comp angularExponentialKernel_continuous

theorem angularExponentialEigenvalue_continuous (n:ℕ):
    Continuous (angularExponentialEigenvalue n) :=
  (angularHalfCoefficientCLM n).continuous.comp angularExponentialKernel_continuous

variable {T X Y:Type*}
  [TopologicalSpace T] [T2Space T] [CompactSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

abbrev TubeAngularOp:=TubeAngularL2→L[ℂ]TubeAngularL2

def angularParamFamily (K w:C(T×(X×Y),ℂ)):C(T×(X×Y),TubeAngularOp) :=
  ⟨fun p=>K p • angularExponentialOperator (w p),
    K.continuous.smul (angularExponentialOperator_continuous.comp w.continuous)⟩

def angularParamScalarFamily (n:ℕ) (K w:C(T×(X×Y),ℂ)):C(T×(X×Y),ℂ) :=
  ⟨fun p=>K p*angularExponentialEigenvalue n (w p),
    K.continuous.mul ((angularExponentialEigenvalue_continuous n).comp w.continuous)⟩

def angularParamKernel (η:Measure T) (K w:C(T×(X×Y),ℂ)):C(X×Y,TubeAngularOp) :=
  ∫ t,(angularParamFamily K w).curry t ∂η

def angularParamScalarKernel (η:Measure T) (n:ℕ) (K w:C(T×(X×Y),ℂ)):C(X×Y,ℂ) :=
  ∫ t,(angularParamScalarFamily n K w).curry t ∂η

theorem angularParamKernel_apply (η:Measure T) [IsFiniteMeasure η]
    (K w:C(T×(X×Y),ℂ)) (x:X) (y:Y):
    angularParamKernel η K w (x,y)=
      ∫ t,K (t,(x,y)) • angularExponentialOperator (w (t,(x,y))) ∂η := by
  have eval_generic {Z:Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
      [NormedSpace ℂ Z] [IsScalarTower ℝ ℂ Z] [CompleteSpace Z]
      (A:C(T×(X×Y),Z)):
      ((∫ t,A.curry t ∂η):C(X×Y,Z)) (x,y)=∫ t,A (t,(x,y)) ∂η := by
    have hA:Integrable (fun t:T=>A.curry t) η:=
      A.curry.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let L:C(X×Y,Z)→L[ℂ]Z:=ContinuousMap.evalCLM ℂ (x,y)
    have he:=L.integral_comp_comm hA
    simpa [L,ContinuousMap.evalCLM_apply] using he.symm
  simpa [angularParamKernel,angularParamFamily] using eval_generic (angularParamFamily K w)

theorem angularParamScalarKernel_apply (η:Measure T) [IsFiniteMeasure η]
    (n:ℕ) (K w:C(T×(X×Y),ℂ)) (x:X) (y:Y):
    angularParamScalarKernel η n K w (x,y)=
      ∫ t,K (t,(x,y))*angularExponentialEigenvalue n (w (t,(x,y))) ∂η := by
  let A:=angularParamScalarFamily n K w
  have hA:Integrable (fun t=>A.curry t) η:=by
    simpa only [integrableOn_univ] using
      A.curry.continuous.continuousOn.integrableOn_compact isCompact_univ
  have he: (∫ t,ContinuousMap.evalCLM ℂ (x,y) (A.curry t) ∂η)=
      ContinuousMap.evalCLM ℂ (x,y) (∫ t,A.curry t ∂η):=
    (ContinuousMap.evalCLM ℂ (x,y)).integral_comp_comm hA
  simpa [angularParamScalarKernel,A,angularParamScalarFamily] using he.symm

theorem angularParamKernel_projection (η:Measure T) [IsFiniteMeasure η]
    (K w:C(T×(X×Y),ℂ)) (n:ℕ) (x:X) (y:Y) (f:TubeAngularL2):
    angularZonalProj n (angularParamKernel η K w (x,y) f)=
      angularParamScalarKernel η n K w (x,y) • angularZonalProj n f := by
  rw [angularParamKernel_apply,angularParamScalarKernel_apply]
  let A:=fun t=>K (t,(x,y)) • angularExponentialOperator (w (t,(x,y)))
  let L:TubeAngularOp→L[ℂ]TubeAngularL2:=
    (angularZonalProj n).comp (ContinuousLinearMap.apply ℂ TubeAngularL2 f)
  have hA:Integrable A η:=by
    have hcont:Continuous A:=
      (angularParamFamily K w).continuous.comp (continuous_id.prodMk continuous_const)
    simpa only [integrableOn_univ] using hcont.continuousOn.integrableOn_compact isCompact_univ
  change L (∫ t,A t ∂η)=_
  rw [←L.integral_comp_comm hA]
  simp only [L,A,ContinuousLinearMap.comp_apply,ContinuousLinearMap.apply_apply]
  change (∫ t,angularZonalProj n (K (t,(x,y)) • angularExponentialOperator (w (t,(x,y))) f) ∂η)=_
  simp_rw [map_smul,angular_projection_exp_left,smul_smul]
  rw [integral_smul_const]

def radialOperatorKernel (μ:Measure X) (W:C(X×Y,TubeAngularOp))
    (f:C(X,TubeAngularL2)):C(Y,TubeAngularL2) :=
  let A:C(X×Y,TubeAngularL2):=
    ⟨fun p=>W p (f p.1),by fun_prop⟩
  ∫ x,A.curry x ∂μ

theorem radialOperatorKernel_apply (μ:Measure X) [IsFiniteMeasure μ]
    (W:C(X×Y,TubeAngularOp)) (f:C(X,TubeAngularL2)) (y:Y):
    radialOperatorKernel μ W f y=∫ x,W (x,y) (f x) ∂μ := by
  let A:C(X×Y,TubeAngularL2):=
    ⟨fun p=>W p (f p.1),by fun_prop⟩
  have hA:Integrable (fun x=>A.curry x) μ:=by
    simpa only [integrableOn_univ] using
      A.curry.continuous.continuousOn.integrableOn_compact isCompact_univ
  have he: (∫ x,ContinuousMap.evalCLM ℂ y (A.curry x) ∂μ)=
      ContinuousMap.evalCLM ℂ y (∫ x,A.curry x ∂μ):=
    (ContinuousMap.evalCLM ℂ y).integral_comp_comm hA
  simpa [radialOperatorKernel,A] using he.symm

/-- Exact scalar radial projection of the actual two successive
integrals. The complex signed frequency weights are retained. -/
theorem integratedAngularRadial_projection (μ:Measure X) [IsFiniteMeasure μ]
    (η:Measure T) [IsFiniteMeasure η] (K w:C(T×(X×Y),ℂ))
    (n:ℕ) (f:C(X,TubeAngularL2)) (y:Y):
    angularZonalProj n (radialOperatorKernel μ (angularParamKernel η K w) f y)=
      radialAngularBlock μ (angularParamScalarKernel η n K w) n f y := by
  rw [radialOperatorKernel_apply]
  let A:=fun x=>angularParamKernel η K w (x,y) (f x)
  have hA:Integrable A μ:=by
    have h:Continuous A:=by unfold A;fun_prop
    simpa only [integrableOn_univ] using h.continuousOn.integrableOn_compact isCompact_univ
  change angularZonalProj n (∫ x,A x ∂μ)=_
  rw [←(angularZonalProj n).integral_comp_comm hA]
  unfold radialAngularBlock
  rw [radialVectorKernel_apply]
  apply integral_congr_ae
  filter_upwards with x
  exact angularParamKernel_projection η K w n x y (f x)

/-- Actual full angular reduction of the integrated radial kernel.
A bound on every true scalar radial harmonic block implies the same
bound on the entire Hilbert-valued radial output. No angular
multiplicity factor, finite cutoff, or world-space norm assumption. -/
theorem integratedAngularRadial_full_bound (μ:Measure X) [IsFiniteMeasure μ]
    (ν:Measure Y) [IsFiniteMeasure ν] (η:Measure T) [IsFiniteMeasure η]
    (K w:C(T×(X×Y),ℂ)) {M:ℝ} (hM:0≤M)
    (hScalar:∀n:ℕ,radialScalarEstimate μ ν (angularParamScalarKernel η n K w) M)
    (f:C(X,TubeAngularL2)):
    (∫ y,‖radialOperatorKernel μ (angularParamKernel η K w) f y‖^2 ∂ν)≤
      M^2*(∫ x,‖f x‖^2 ∂μ) := by
  let G:=radialOperatorKernel μ (angularParamKernel η K w) f
  let H (N:ℕ):=finiteRadialAngularBlock μ (Finset.range N)
    (fun n=>angularParamScalarKernel η n K w) f
  have hEq(N:ℕ)(y:Y):angularPartialResolution N (G y)=H N y:=by
    rw [angularPartialResolution_sum]
    unfold H finiteRadialAngularBlock
    simp_rw [ContinuousMap.sum_apply]
    apply Finset.sum_congr rfl
    intro n hn
    exact integratedAngularRadial_projection μ η K w n f y
  have hG:Integrable (fun y=>‖G y‖^2) ν:=by
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have ht:Tendsto (fun N=>∫ y,‖H N y‖^2 ∂ν) atTop (𝓝 (∫ y,‖G y‖^2 ∂ν)):=by
    apply tendsto_integral_of_dominated_convergence (μ:=ν)
      (bound:=fun y=>‖G y‖^2)
    · exact fun N=>(show Continuous (fun y=>‖H N y‖^2) from by fun_prop).aestronglyMeasurable
    · exact hG
    · intro N
      filter_upwards with y
      rw [Real.norm_of_nonneg (sq_nonneg _),←hEq N y]
      apply pow_le_pow_left₀ (norm_nonneg _)
      calc
        _ ≤ ‖angularPartialResolution N‖*‖G y‖:=
          (angularPartialResolution N).le_opNorm _
        _ ≤ _:=by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (angularPartialResolution_norm N) (norm_nonneg _)
    · filter_upwards with y
      simpa only [←hEq] using (angularPartialResolution_strong (G y)).norm.pow 2
  exact le_of_tendsto ht (Filter.Eventually.of_forall fun N=>
    finite_radial_angular_bound μ ν _ _ hM (fun n _=>hScalar n) f)

#print axioms angular_projection_exp_left
#print axioms angularExponentialOperator_continuous
#print axioms angularParamKernel_projection
#print axioms integratedAngularRadial_projection
#print axioms integratedAngularRadial_full_bound
end Wigner.Opposing.Tube
