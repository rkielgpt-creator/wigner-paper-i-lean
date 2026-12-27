module
public import WignerOpposingTubeCartesianPairDot

@[expose] public section

/-! The purely scalar compact three-integral permutation, separated
from the operator-valued pairing to avoid elaboration of the entire
angular Hilbert operator when checking elementary Fubini. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Function

variable {T X Y:Type*}
  [MetricSpace T] [CompactSpace T] [SecondCountableTopology T]
  [MeasurableSpace T] [BorelSpace T]
  [MetricSpace X] [CompactSpace X] [SecondCountableTopology X]
  [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [CompactSpace Y] [SecondCountableTopology Y]
  [MeasurableSpace Y] [BorelSpace Y]

theorem tube_compact_triple_cycle
    (η:Measure T) [IsFiniteMeasure η] (μ:Measure X) [IsFiniteMeasure μ]
    (ν:Measure Y) [IsFiniteMeasure ν] (F:C(T×(X×Y),ℂ)):
    (∫ t,∫ y,∫ x,F (t,(x,y)) ∂μ ∂ν ∂η)=
      ∫ y,∫ x,∫ t,F (t,(x,y)) ∂η ∂μ ∂ν:=by
  have hMap:Continuous (fun p:(T×Y)×X=>(p.1.1,(p.2,p.1.2))):=
    (continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.prodMk (continuous_snd.comp continuous_fst))
  have hF:Continuous (Function.uncurry (fun p:T×Y=>fun x:X=>F (p.1,(x,p.2)))):=
    F.continuous.comp hMap
  have hInt:Continuous (Function.uncurry (fun t:T=>fun y:Y=>∫ x,F (t,(x,y)) ∂μ)):=
    tube_compact_integral_continuous (A:=T×Y) (B:=X) μ _ hF
  have hSwap(y:Y):
      (∫ t,∫ x,F (t,(x,y)) ∂μ ∂η)=(∫ x,∫ t,F (t,(x,y)) ∂η ∂μ):=by
    have hEmbed:Continuous (fun p:T×X=>(p.1,(p.2,y))):=
      continuous_fst.prodMk (continuous_snd.prodMk continuous_const)
    have hFy:Continuous (Function.uncurry (fun t:T=>fun x:X=>F (t,(x,y)))):=
      F.continuous.comp hEmbed
    exact tube_compact_integral_swap (A:=T) (B:=X) η μ _ hFy
  calc
    _ = ∫ y,∫ t,∫ x,F (t,(x,y)) ∂μ ∂η ∂ν:=
      tube_compact_integral_swap (A:=T) (B:=Y) η ν _ hInt
    _ = _ :=integral_congr_ae (Filter.Eventually.of_forall hSwap)

#print axioms tube_compact_triple_cycle
end Wigner.Opposing.Tube
