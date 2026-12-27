module
public import ShellVolume
public import ShellAmplitude

@[expose] public section
namespace Flandrin
open Set Finset Real MeasureTheory
noncomputable section
def roundBand (d:ℕ)(A B:ℝ):Set (PhaseX d):=roundBall d B \ roundBall d A
theorem roundBand_mem {d:ℕ} {x:PhaseX d} {A B:ℝ}:x∈roundBand d A B ↔ A<roundEnergy x ∧ roundEnergy x≤B:=by
 change (roundEnergy x≤B ∧ ¬roundEnergy x≤A) ↔ _;simp [and_comm]
theorem roundBand_measure_lower (d:ℕ) {T h:ℝ} (hT:0<T) (hh:0≤h):
 unitRoundMass (d+1)*h*T^d≤(phaseVolume (d+1)).real (roundBand (d+1) T (T+h)) := by
  letI : IsFiniteMeasureOnCompacts (phaseVolume (d+1)) := by unfold phaseVolume; infer_instance
  have hS:roundBall (d+1) T⊆roundBall (d+1) (T+h):=by
    intro x hx;change roundEnergy x≤T+h;change roundEnergy x≤T at hx;linarith
  have hf:(phaseVolume (d+1)) (roundBall (d+1) (T+h))≠⊤:= (phaseCut_compact _ (fun _=>zero_lt_one) _ (by positivity :0≤T+h)).measure_lt_top.ne
  have ht:0<T+h:=by linarith
  rw [roundBand,measureReal_sdiff hS (phaseCut_closed _ _).measurableSet hf,roundBall_mass _ _ ht,roundBall_mass _ _ hT]
  have hp:T^d≤(T+h)^d:=pow_le_pow_left₀ hT.le (by linarith) d
  have H:=mul_le_mul_of_nonneg_right hp ht.le
  have H':=(mul_le_mul_of_nonneg_right H (unitRoundMass_pos (d+1)).le)
  rw [pow_succ,pow_succ];nlinarith only [H']
theorem roundBand_meas (d:ℕ) (A B:ℝ):MeasurableSet (roundBand d A B):=
 (phaseCut_closed _ _).measurableSet.diff (phaseCut_closed _ _).measurableSet
#print axioms roundBand_measure_lower
end
end Flandrin