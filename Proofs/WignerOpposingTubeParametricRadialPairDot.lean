module
public import WignerOpposingTubeCompactTripleFubiniDot

@[expose] public section

/-! Pointwise angular operator pairing, pointwise radial pairing and
their exact signed finite parameter composition. Pure scalar Fubini
is a separate declaration, leaving each proof with a bounded local
typeclass/elaboration closure. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Function
open scoped InnerProductSpace ComplexInnerProductSpace BigOperators ComplexConjugate

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 500000

variable {T X Y:Type*}
  [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

def tubeParamInnerCM (K w:C(T×(X×Y),ℂ))
    (f:C(X,TubeAngularL2)) (g:C(Y,TubeAngularL2)):
    C(T×(X×Y),ℂ):=
  let A:=angularParamFamily K w
  ⟨fun p=>inner ℂ (g p.2.2) (A p (f p.2.1)),
    continuous_inner.comp
      ((g.continuous.comp (continuous_snd.comp continuous_snd)).prodMk
       (A.continuous.clm_apply (f.continuous.comp (continuous_fst.comp continuous_snd))))⟩

theorem tubeParamInnerCM_apply (K w:C(T×(X×Y),ℂ))
    (f:C(X,TubeAngularL2)) (g:C(Y,TubeAngularL2)) (t:T) (x:X) (y:Y):
    tubeParamInnerCM K w f g (t,(x,y))=
      K (t,(x,y))*inner ℂ (g y) (angularExponentialOperator (w (t,(x,y))) (f x)):=by
  change inner ℂ (g y) (K (t,(x,y)) • angularExponentialOperator (w (t,(x,y))) (f x))=_
  rw [inner_smul_right]

theorem tube_parametric_inner_frequency
    (η:Measure T) [IsFiniteMeasure η] (K w:C(T×(X×Y),ℂ))
    (f:C(X,TubeAngularL2)) (g:C(Y,TubeAngularL2)) (x:X) (y:Y):
    (∫ t,tubeParamInnerCM K w f g (t,(x,y)) ∂η)=
      inner ℂ (g y) (angularParamKernel η K w (x,y) (f x)):=by
  let A:T→TubeAngularOp:=fun t=>angularParamFamily K w (t,(x,y))
  have hA:Continuous A:=(angularParamFamily K w).continuous.comp
    (continuous_id.prodMk continuous_const)
  have hAi:Integrable A η:=hA.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let L:TubeAngularOp→L[ℂ]ℂ:=(innerSL ℂ (g y)).comp
    (ContinuousLinearMap.apply ℂ TubeAngularL2 (f x))
  have hI:angularParamKernel η K w (x,y)=∫ t,A t ∂η:=
    angularParamKernel_apply η K w x y
  rw [hI]
  change (∫ t,L (A t) ∂η)=L (∫ t,A t ∂η)
  exact L.integral_comp_comm hAi

theorem tube_radialOperator_inner
    (μ:Measure X) [IsFiniteMeasure μ] (W:C(X×Y,TubeAngularOp))
    (f:C(X,TubeAngularL2)) (g:C(Y,TubeAngularL2)) (y:Y):
    (∫ x,inner ℂ (g y) (W (x,y) (f x)) ∂μ)=
      inner ℂ (g y) (radialOperatorKernel μ W f y):=by
  let F:X→TubeAngularL2:=fun x=>W (x,y) (f x)
  have hF:Continuous F:=(W.continuous.comp (continuous_id.prodMk continuous_const)).clm_apply f.continuous
  have hi:Integrable F μ:=hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [radialOperatorKernel_apply]
  exact (innerSL ℂ (g y)).integral_comp_comm hi

theorem tube_parametric_radial_inner_pair
    (η:Measure T) [IsFiniteMeasure η]
    (μ:Measure X) [IsFiniteMeasure μ] (ν:Measure Y) [IsFiniteMeasure ν]
    (K w:C(T×(X×Y),ℂ)) (f:C(X,TubeAngularL2)) (g:C(Y,TubeAngularL2)):
    (∫ t,∫ y,∫ x,K (t,(x,y))*inner ℂ (g y)
      (angularExponentialOperator (w (t,(x,y))) (f x)) ∂μ ∂ν ∂η)=
      ∫ y,inner ℂ (g y) (radialOperatorKernel μ (angularParamKernel η K w) f y) ∂ν:=by
  let H:=tubeParamInnerCM K w f g
  let W:=angularParamKernel η K w
  have h0:
      (∫ t,∫ y,∫ x,K (t,(x,y))*inner ℂ (g y)
        (angularExponentialOperator (w (t,(x,y))) (f x)) ∂μ ∂ν ∂η)=
        ∫ t,∫ y,∫ x,H (t,(x,y)) ∂μ ∂ν ∂η:=by
    apply integral_congr_ae
    filter_upwards with t
    apply integral_congr_ae
    filter_upwards with y
    exact integral_congr_ae (Filter.Eventually.of_forall
      (fun x=>(tubeParamInnerCM_apply K w f g t x y).symm))
  have hFinal(y:Y):
      (∫ x,∫ t,H (t,(x,y)) ∂η ∂μ)=
        inner ℂ (g y) (radialOperatorKernel μ W f y):=by
    calc
      _ = ∫ x,inner ℂ (g y) (W (x,y) (f x)) ∂μ:=
        integral_congr_ae (Filter.Eventually.of_forall
          (fun x=>tube_parametric_inner_frequency η K w f g x y))
      _ = _ :=tube_radialOperator_inner μ W f g y
  rw [h0,tube_compact_triple_cycle η μ ν H]
  exact integral_congr_ae (Filter.Eventually.of_forall hFinal)

#print axioms tubeParamInnerCM_apply
#print axioms tube_parametric_inner_frequency
#print axioms tube_radialOperator_inner
#print axioms tube_parametric_radial_inner_pair
end Wigner.Opposing.Tube
