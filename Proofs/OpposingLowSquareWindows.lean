module
public import OpposingLowSquareAngular

@[expose] public section

/-! Uniform scalar bounds on geometrically moving input intervals
give a square estimate without summing a constant over q. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingTemporal Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four retainedBlock LowMask)
open scoped InnerProductSpace Topology Real
variable {D P : ℝ} {I : Finset ℤ} {ι : Type*} {A : Finset ι}
variable {F G : ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ}

theorem SquarePair.of_bessel {B : ι → ℤ → Operator ℝ} {C H : ι → ℝ}
    (hB : ∀ k ∈ A, Bessel (B k) (C k)) (hH : ∀ k ∈ A, 0 ≤ H k)
    (hF : ∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
      ‖F i ℓ v f‖ ≤ ∑ k ∈ A, H k * (‖v‖ * ‖B k i (f:Data ℝ)‖)) :
    SquarePair I F (∑ k ∈ A, H k * C k) := by
  refine ⟨Finset.sum_nonneg fun k hk => mul_nonneg (hH k hk) (hB k hk).nonneg,?_⟩
  intro ℓ v f
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i h => hF i h ℓ (v i) f)).trans ?_)
  rw [Finset.sum_comm,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k hk
  rw [← Finset.mul_sum]
  calc
    _ ≤ H k * (√(∑ i ∈ I, ‖v i‖^2) * (C k * ‖f‖)) :=
      mul_le_mul_of_nonneg_left ((Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans
       (mul_le_mul_of_nonneg_left ((hB k hk).root I (f:Data ℝ)) (Real.sqrt_nonneg _))) (hH k hk)
    _ = _ := by ring

theorem SquarePair.of_windows {a b S p H : ι → ℝ} {w : ι → ℕ}
    (hw : ∀ k ∈ A, 0 < a k ∧ 0 < S k ∧ 1 < p k ∧ b k ≤ a k*(p k)^(w k))
    (hH : ∀ k ∈ A, 0 ≤ H k)
    (hF : ∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy),
      ‖F i ℓ v f‖ ≤ ∑ k ∈ A, H k *
        (‖v‖ * ‖posOp (energyWindow (a k) (b k) (S k*(p k)^i)) (f:Data ℝ)‖)) :
    SquarePair I F (∑ k ∈ A, H k * overlapFactor (w k)) := by
  refine SquarePair.of_bessel
    (B:=fun k i => posOp (energyWindow (a k) (b k) (S k*(p k)^i)))
    (C:=fun k => overlapFactor (w k)) ?_ hH hF
  intro k hk
  obtain ⟨ha,hs,hp,h⟩ := hw k hk
  exact (energyWindow_overlap ha hs hp h).analysis (LinearIsometryEquiv.refl ℂ (Data ℝ))

theorem SquarePair.mono (h : SquarePair I F D) (hle : D ≤ P) : SquarePair I F P := by
  refine ⟨h.1.trans hle,?_⟩
  intro ℓ v f
  exact (h.2 ℓ v f).trans (mul_le_mul_of_nonneg_right hle (by positivity))

theorem SquarePair.add (h : SquarePair I F D) (h' : SquarePair I G P) :
    SquarePair I (fun i ℓ v f => F i ℓ v f + G i ℓ v f) (D+P) := by
  refine ⟨add_nonneg h.1 h'.1,?_⟩
  intro ℓ v f
  rw [Finset.sum_add_distrib,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h.2 ℓ v f) (h'.2 ℓ v f))

theorem SquarePair.congr (h : SquarePair I F D)
    (he : ∀ i ∈ I, ∀ (ℓ : ℕ) (v f : positiveEnergy), F i ℓ v f = G i ℓ v f) :
    SquarePair I G D := by
  refine ⟨h.1,?_⟩
  intro ℓ v f
  rw [← Finset.sum_congr rfl (fun i hi => he i hi ℓ (v i) f)]
  exact h.2 ℓ v f

end Flandrin.OpposingTemporal.Stationary.Low
