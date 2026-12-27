module
public import OpposingLowSquareAngular

@[expose] public section

/-! The adjoint Bessel inequality converts the scalar square estimate
into a synthesis estimate with the actual output multipliers. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real

variable {D P : ℝ} {I : Finset ℤ}
variable {R B : ℤ → Operator Four} {Q : ℤ → Symbol Four}

theorem SquarePair.synthesis {F : ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ}
    (h : SquarePair I F D)
    (hz : ∀ i ∈ I, ∀ v f : Data Four, HasSum (fun n : HarmonicLabel => F i n.1
      (modeCoeff harmonicCopy v n) (modeCoeff harmonicCopy f n)) ⟪v,R i f⟫_ℂ)
    (hb : Left B Q) (hq : Overlap Q P) :
    ‖∑ i ∈ I, (synthesisOp B Q i).comp (R i)‖ ≤ P*D := by
  let T := ∑ i ∈ I, (synthesisOp B Q i).comp (R i)
  have hp := (hb.bessel hq).nonneg
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hp h.1)
  intro x
  let y := T x
  let v := fun i => ContinuousLinearMap.adjoint (synthesisOp B Q i) y
  have hy : ‖y‖^2 ≤ ‖y‖ * (P*D*‖x‖) := by
    calc
      _ = ‖⟪y,y⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K,norm_pow]; simp
      _ = ‖∑ i ∈ I, ⟪v i,R i x⟫_ℂ‖ := by
        change ‖⟪y,T x⟫_ℂ‖ = _
        simp only [v,T,op_sum_apply,inner_sum,ContinuousLinearMap.adjoint_inner_left,
          ContinuousLinearMap.comp_apply]
      _ ≤ D * (√(∑ i ∈ I, ‖v i‖^2) * ‖x‖) :=
        harmonic_square_bound v x h (z:=fun i => ⟪v i,R i x⟫_ℂ)
          (fun i hi => hz i hi (v i) x)
      _ ≤ D * (P*‖y‖ * ‖x‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right ((hb.bessel hq).root I y) (norm_nonneg _)) h.1
      _ = _ := by ring
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with h0 | h0
  · rw [← h0]
    exact mul_nonneg (mul_nonneg hp h.1) (norm_nonneg _)
  · rw [sq] at hy
    exact le_of_mul_le_mul_left hy h0

end Flandrin.OpposingTemporal.Stationary.Low
