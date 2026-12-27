module
public import OpposingLowSquareModes
public import OpposingLowSquareInput

@[expose] public section

/-! Truncation of the radial input at the tiny-energy threshold
preserves every position window bound used in synthesis. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingGlobal Flandrin.OpposingShell Wigner.PaperOneTrapasso

def tinyLower (M : ℝ) (i : ℤ) (f : positiveEnergy) : positiveEnergy :=
  (tiny_split f (tinyEnergy M (dyadic i))).choose

def tinyUpper (M : ℝ) (i : ℤ) (f : positiveEnergy) : positiveEnergy :=
  (tiny_split f (tinyEnergy M (dyadic i))).choose_spec.choose

theorem tiny_sections (M : ℝ) (i : ℤ) (f : positiveEnergy) :
    let g := tinyLower M i f
    let h := tinyUpper M i f
    let A := tinyEnergy M (dyadic i)
    ‖g‖ ≤ ‖f‖ ∧ ‖h‖ ≤ ‖f‖ ∧ (f:Data ℝ) = (g:Data ℝ) + (h:Data ℝ) ∧
      (∀ᵐ V, A < V → (g:Data ℝ) V = 0) ∧
      (∀ᵐ V, V < A → (h:Data ℝ) V = 0) ∧
      (∀ᵐ V, A ≤ V → (h:Data ℝ) V = (f:Data ℝ) V) :=
  (tiny_split f (tinyEnergy M (dyadic i))).choose_spec.choose_spec

theorem tinyUpper_posOp (M : ℝ) (i : ℤ) (f : positiveEnergy) (P : Symbol ℝ) :
    ‖posOp P (tinyUpper M i f:Data ℝ)‖ ≤ ‖posOp P (f:Data ℝ)‖ := by
  obtain ⟨_,_,_,_,h₁,h₂⟩ := tiny_sections M i f
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [pos_ae P (tinyUpper M i f:Data ℝ),pos_ae P (f:Data ℝ),h₁,h₂]
    with u hu hv hx hy
  rw [hu,hv]
  rcases lt_or_ge u (tinyEnergy M (dyadic i)) with h|h
  · rw [hx h,mul_zero,norm_zero]
    exact norm_nonneg _
  · rw [hy h]

theorem SquarePair.of_truncated_windows {I : Finset ℤ} {D M : ℝ}
    {F : ℤ → ℕ → positiveEnergy → positiveEnergy → ℂ} {ι : Type*}
    {a b S p H : ℕ → ι → ℝ} {w : ℕ → ι → ℕ} {s : ℕ → Finset ι}
    (hw : ∀ n k, k ∈ s n → 0 < a n k ∧ 0 < S n k ∧ 1 < p n k ∧
      b n k ≤ a n k*(p n k)^(w n k))
    (hH : ∀ n k, k ∈ s n → 0 ≤ H n k)
    (hs : ∀ n, ∑ k ∈ s n, H n k * overlapFactor (w n k) ≤ D)
    (hF : ∀ i ∈ I, ∀ (n : ℕ) (v f : positiveEnergy),
      (∀ᵐ V, V < tinyEnergy M (dyadic i) → (f:Data ℝ) V = 0) →
      ‖F i n v f‖ ≤ ∑ k ∈ s n, H n k *
        (‖v‖ * ‖posOp (energyWindow (a n k) (b n k) (S n k*(p n k)^i)) (f:Data ℝ)‖)) :
    SquarePair I (fun i n v f => F i n v (tinyUpper M i f)) D := by
  refine SquarePair.of_mode_windows hw hH hs ?_
  intro i hi n v f
  refine (hF i hi n v _ (tiny_sections M i f).2.2.2.2.1).trans (Finset.sum_le_sum ?_)
  intro k hk
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tinyUpper_posOp M i f _) (norm_nonneg _)) (hH n k hk)

end Flandrin.OpposingTemporal.Stationary.Low
