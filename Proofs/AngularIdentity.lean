module
public import TorusFiber
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

@[expose] public section
namespace Flandrin
open Finset Real Complex MeasureTheory Set
noncomputable section
theorem radial_angular_integral {d k:ℕ} (hk:0<k) (ϵ:(Fin d→ℕ)→ℝ) (he:∀i,ϵ i=1 ∨ ϵ i= -1)
 (h:ℝ→ℝ) (hc:Continuous h) (U:ℝ) (hU:0≤U):
 (∫x in roundBall d U,h (roundEnergy x)*(signedShell k ϵ (phaseZ x)).re^2 ∂phaseVolume d)=
 ∫x in roundBall d U,h (roundEnergy x)*(roundEnergy x)^k/2 ∂phaseVolume d := by
  letI : IsProbabilityMeasure (torusProb d) := by unfold torusProb; infer_instance
  letI : SigmaFinite (phaseVolume d) := by unfold phaseVolume; infer_instance
  let E:=roundBall d U
  let A(x:PhaseX d):ℝ:=h (roundEnergy x)*(signedShell k ϵ (phaseZ x)).re^2
  let K(θ:Fin d→TorusOne)(x:PhaseX d):ℝ:=A (coordPhase θ x)
  let μ:= (phaseVolume d).restrict E
  letI:IsFiniteMeasure μ:=phaseCut_finite _ (fun _=>zero_lt_one) U hU
  have hA:Continuous A:= (hc.comp (show Continuous (@roundEnergy d) by unfold roundEnergy quadraticWindow;fun_prop)).mul ((Complex.continuous_re.comp (signed_phase_cont ϵ)).pow _)
  have hK:Continuous (Function.uncurry K):=hA.comp coordPhase_joint
  have hcomp:IsCompact E:=phaseCut_compact _ (fun _=>zero_lt_one) U hU
  have hi:Integrable (Function.uncurry K) ((torusProb d).prod μ):=by
    letI:IsFiniteMeasureOnCompacts ((torusProb d).prod (phaseVolume d)):=by unfold phaseVolume torusProb;infer_instance
    have hi':IntegrableOn (Function.uncurry K) ((Set.univ:Set (Fin d→TorusOne))×ˢ E) ((torusProb d).prod (phaseVolume d)):=hK.continuousOn.integrableOn_compact (isCompact_univ.prod hcomp)
    unfold IntegrableOn at hi'
    rw [←Measure.prod_restrict,Measure.restrict_univ] at hi'
    exact hi'
  have rot(θ:Fin d→TorusOne):∫x,K θ x ∂μ=∫x,A x ∂μ :=by
    have hpre:(coordPhase θ) ⁻¹' E=E:=by
      ext x;change roundEnergy (coordPhase θ x)≤U ↔ roundEnergy x≤U;rw [torus_round]
    have emb:MeasurableEmbedding (coordPhase θ):=(coordPhase θ).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have H:=(coordPhase_preserving θ).setIntegral_preimage_emb emb A E
    rw [hpre] at H;exact H
  have fiber(x:PhaseX d):∫θ,K θ x ∂torusProb d=h (roundEnergy x)*(roundEnergy x)^k/2:=by
    simp only [K,A,torus_round,integral_const_mul,actual_torus_fiber hk ϵ he];ring
  change (∫x,A x ∂μ)=∫x,h (roundEnergy x)*(roundEnergy x)^k/2 ∂μ
  calc _=(∫θ,(∫x,K θ x ∂μ) ∂torusProb d):=by simp [rot,Measure.real]
       _=∫x,(∫θ,K θ x ∂torusProb d) ∂μ:=integral_integral_swap hi
       _=_:=by simp_rw [fiber]
#print axioms radial_angular_integral
end
end Flandrin