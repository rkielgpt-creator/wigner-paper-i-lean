module
public import OpposingLowSquareWindows

@[expose] public section

/-! Harmonic degrees may use different moving windows and weights.
Only the final bound is taken uniformly in degree. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real
variable {D P : ℝ} {I : Finset ℤ} {ι : Type*} {A : Finset ι}
variable {F G : ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ}


theorem SquarePair.of_degrees (h : ∀ n : ℕ, SquarePair I (fun i _ v f => F i n v f) D) :
    SquarePair I F D := by
  exact ⟨(h 0).1,fun ℓ v f => (h ℓ).2 ℓ v f⟩

theorem SquarePair.of_mode_windows {a b S p H : ℕ → ι → ℝ} {w : ℕ → ι → ℕ}
    {s : ℕ → Finset ι}
    (hw : ∀ n k, k ∈ s n → 0 < a n k ∧ 0 < S n k ∧ 1 < p n k ∧
      b n k ≤ a n k*(p n k)^(w n k))
    (hH : ∀ n k, k ∈ s n → 0 ≤ H n k)
    (hs : ∀ n, ∑ k ∈ s n, H n k * overlapFactor (w n k) ≤ D)
    (hF : ∀ i ∈ I, ∀ (n : ℕ) (v f : positiveEnergy),
      ‖F i n v f‖ ≤ ∑ k ∈ s n, H n k *
        (‖v‖ * ‖posOp (energyWindow (a n k) (b n k) (S n k*(p n k)^i)) (f:Data ℝ)‖)) :
    SquarePair I F D := by
  apply SquarePair.of_degrees
  intro n
  exact (SquarePair.of_windows (hw n) (hH n)
    (F:=fun i _ v f => F i n v f) (fun i hi _ v f => hF i hi n v f)).mono (hs n)

theorem SquarePair.of_absolute {R : ℤ → ℝ} (hR : ∀ i ∈ I, 0 ≤ R i)
    (hF : ∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
      ‖F i ℓ v f‖ ≤ R i * (‖v‖ * ‖f‖)) :
    SquarePair I F (∑ i ∈ I, R i) := by
  refine ⟨Finset.sum_nonneg hR,?_⟩
  intro ℓ v f
  rw [Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro i hi
  have hv : ‖v i‖ ≤ √(∑ j ∈ I, ‖v j‖^2) :=
    (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
      (Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun j => ‖v j‖^2)
        (fun _ _ => sq_nonneg _) hi))
  exact (hF i hi ℓ (v i) f).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv (norm_nonneg _)) (hR i hi))

end Flandrin.OpposingTemporal.Stationary.Low
