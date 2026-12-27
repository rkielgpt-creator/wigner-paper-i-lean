module
public import ShellHopf
public import FlatPhysical
public import HermiteRegion
public import ShellVolume
public import LevelSelection

@[expose] public section
namespace Flandrin
open Finset Complex Real MeasureTheory Set
noncomputable section
theorem energy_quarter {d:ℕ} (x:PhaseX d):
 energies (hopfTurn d x)=energies x := by
  funext i;unfold energies energyOne
  rw [hopfTurn_pair];simp [add_comm]
theorem round_quarter {d:ℕ} (x:PhaseX d):
 roundEnergy (hopfTurn d x)=roundEnergy x := by
  unfold roundEnergy quadraticWindow;apply Finset.sum_congr rfl;intro i _
  rw [hopfTurn_pair];simp [add_comm]
theorem vacuum_self_hopf {d:ℕ} (x:PhaseX d):
 wignerPhase (physicalHermite (0:Fin d→ℕ)) (physicalHermite 0) (hopfTurn d x)=
 wignerPhase (physicalHermite (0:Fin d→ℕ)) (physicalHermite 0) x := by
  rw [hermite_wigner_phase,hermite_wigner_phase,energy_quarter]
/-- Actual cancellation of the two physical self-Wigner contributions in the
mixed unit state's first signed moment, not a spectral model. H only needs the
stated sign symmetry and bounded measurability on a ball. -/
theorem isolate_vacuum_shell {d k:ℕ} (v:(Fin d→ℕ)→ℂ) {U:ℝ} (hU:0≤U)
 (H:PhaseX d→ℝ) (hH:Measurable H) {C:ℝ} (hC:∀x,‖H x‖≤C) (hodd:∀x,H (hopfTurn d x) = -H x):
 (∫x in roundBall d U,H x*(wignerPhase (mixedVacuum (hermiteSuperposition (degreeShell d k) v))
      (mixedVacuum (hermiteSuperposition (degreeShell d k) v)) x).re ∂phaseVolume d)=
 ∫x in roundBall d U,H x*(wignerPhase (hermiteSuperposition (degreeShell d k) v) (physicalHermite (0:Fin d→ℕ)) x).re ∂phaseVolume d := by
  classical
  let ψ:=hermiteSuperposition (degreeShell d k) v
  let g:=physicalHermite (0:Fin d→ℕ)
  let E:=roundBall d U
  have hem:MeasurableSet E:=(phaseCut_closed _ _).measurableSet
  let μ:Measure (PhaseX d):=(phaseVolume d).restrict E
  letI:IsFiniteMeasure μ:=phaseCut_finite _ (fun _=>zero_lt_one) U hU
  let A(x:PhaseX d):ℝ:=H x*((wignerPhase g g x).re+(wignerPhase ψ ψ x).re)/2
  let B(x:PhaseX d):ℝ:=H x*(wignerPhase ψ g x).re
  have I(F G:PhysicalH d):Integrable (fun x=>H x*(wignerPhase F G x).re) μ:=
    (phase_L1 μ F G).re.bdd_mul hH.aestronglyMeasurable (Filter.Eventually.of_forall hC)
  have ia:Integrable A μ:=by
    have h:Integrable (fun x=> (H x*(wignerPhase g g x).re+H x*(wignerPhase ψ ψ x).re)/2) μ:=
      ((I g g).add (I ψ ψ)).div_const 2
    simpa only [A,mul_add] using h
  have hvac:∀x,A (hopfTurn d x)= -A x :=by
    intro x;unfold A;rw [hodd,vacuum_self_hopf,shell_self_hopf];ring
  have hmem(x:PhaseX d):hopfTurn d x∈E↔x∈E :=by
    change roundEnergy (hopfTurn d x)≤U ↔ roundEnergy x≤U;rw [round_quarter]
  have hzero:(∫x,A x ∂μ)=0:=by
    change (∫x in E,A x ∂phaseVolume d)=0;rw [←integral_indicator hem]
    apply hopf_odd_integral
    intro x;by_cases hh:x∈E
    · simp [Set.indicator_of_mem,hh,(hmem x).mpr hh,hvac]
    · simp [Set.indicator_of_notMem,hh,mt (hmem x).mp hh]
  have Eqs(x:PhaseX d):H x*(wignerPhase (mixedVacuum ψ) (mixedVacuum ψ) x).re=A x+B x :=by
    rw [mixedVacuum_wigner];unfold A B g;ring
  change (∫x,H x*(wignerPhase (mixedVacuum ψ) (mixedVacuum ψ) x).re ∂μ)=∫x,B x ∂μ
  simp_rw [Eqs]
  rw [integral_add ia (I ψ g),hzero,zero_add]
#print axioms isolate_vacuum_shell
end
end Flandrin