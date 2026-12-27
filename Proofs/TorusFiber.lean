module
public import TorusRealPart
public import CoordinateTorus
public import ShellContinuity
public import ShellVolume

@[expose] public section
namespace Flandrin
open Finset Complex Real MeasureTheory Set
open scoped ComplexConjugate
noncomputable section
def phaseZ {d:ℕ} (x:PhaseX d):Fin d→ℂ:=classicalParam (qCoord x) (pCoord x)
theorem phaseZ_sq {d:ℕ} (x:PhaseX d):∑i,‖phaseZ x i‖^2=roundEnergy x := by
  unfold roundEnergy quadraticWindow;apply sum_congr rfl;intro i _
  rw [Complex.sq_norm];simp [Complex.normSq_apply,phaseZ,classicalParam,qCoord,pCoord,pow_two]
theorem torus_round {d:ℕ} (θ:Fin d→TorusOne) (x:PhaseX d):
 roundEnergy (coordPhase θ x)=roundEnergy x := by
  rw [←phaseZ_sq,←phaseZ_sq]
  apply sum_congr rfl;intro i _
  change ‖classicalParam _ _ i‖^2=_
  rw [coordPhase_parameter,norm_mul,norm_phaseMon,mul_one];rfl
theorem actual_torus_fiber {d k:ℕ} (hk:0<k) (ϵ:(Fin d→ℕ)→ℝ) (he:∀i,ϵ i=1 ∨ ϵ i= -1) (x:PhaseX d):
 (∫θ,(signedShell k ϵ (phaseZ (coordPhase θ x))).re^2 ∂torusProb d)=(roundEnergy x)^k/2 := by
  let v(α:Fin d→ℕ):ℂ := (ϵ α:ℂ)*shellMon α (phaseZ x)
  have hθ(θ:Fin d→TorusOne):signedShell k ϵ (phaseZ (coordPhase θ x))=
    torusPolynomial (degreeShell d k) v θ := by
    unfold signedShell torusPolynomial
    apply sum_congr rfl;intro α _
    change (ϵ α:ℂ)*shellMon α (classicalParam _ _)=_
    rw [coordPhase_parameter,monomial_twist];simp [v,phaseZ,mul_assoc]
  simp_rw [hθ,torus_real_square hk]
  have hn(α:Fin d→ℕ):‖v α‖^2=‖shellMon α (phaseZ x)‖^2 := by
    rcases he α with h|h <;> simp [v,h]
  simp_rw [hn,monomial_norm_sum,phaseZ_sq]
theorem signed_phase_cont {d k:ℕ} (ϵ:(Fin d→ℕ)→ℝ): Continuous (fun x:PhaseX d=>signedShell k ϵ (phaseZ x)):=by
  unfold signedShell shellMon phaseZ classicalParam qCoord pCoord;fun_prop
theorem coordPhase_joint {d:ℕ}: Continuous (fun p:(Fin d→TorusOne)×PhaseX d =>coordPhase p.1 p.2):=by
  apply continuous_pi;intro i
  simp_rw [coordPhase_pair]
  have hf:Continuous (fun p:(Fin d→TorusOne)×PhaseX d=>phaseMon 1 (p.1 i)) :=
    (phaseMon_cont _).comp ((continuous_apply i).comp continuous_fst)
  fun_prop
#print axioms actual_torus_fiber
#print axioms coordPhase_joint
end
end Flandrin