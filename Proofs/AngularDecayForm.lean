module
public import AngularDecayBlocks
public import StripOperator

@[expose] public section

/-!
Full relative form bound for the averaged bounded ridge operator.
The low block uses angular analyticity through the coefficient estimate.
The complementary square uses the uniform operator norm and high tail.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Wigner.Fock

variable {R S T σ : ℝ}

/-- The relative bound is uniform on every physical L² state, at all
positive Planck parameters. S is an intermediate radius. -/
theorem angular_form_relative (hR : 0 ≤ R) (hRS : R < S) (hST : S < T) (hσ : critical < σ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w : ℝ × ℝ → ℂ} {M : ℝ} (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M),
      (∀ z : ℂ, ‖z‖ < T → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ M * exp (-σ * |(j : ℝ)|)) →
      ∀ {h : ℝ} (hh : 0 < h) (f : WaveSpace),
      ‖inner ℂ f (averageOp hw hM hh f)‖ ≤ C * M * quadratureTail hh R f := by
  obtain ⟨A, hA, ha⟩ := angular_matrix_relative hR hRS hST hσ
  obtain ⟨c, hc, ht⟩ := hermite_tail_high hR hRS
  let q := exp (-(σ - critical))
  have hq : 0 < q := exp_pos _
  have h₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr hσ))
  have hq' := sub_pos.mpr h₁
  refine ⟨A * (2 * (1 - q)⁻¹) + c⁻¹, by positivity, ?_⟩
  intro w M hw hM hz hcoef h hh f
  have hM₀ := (norm_nonneg _).trans (hM (0, 0))
  let p (n : ℕ) := S ^ 2 / 2 ≤ n * h
  have hu (n : ℕ) (hn : p n) : c ≤ hermiteTail h n R := ht h n hh (Or.inl hn)
  have hl (m n : ℕ) (hlo : ¬(p m ∧ p n)) : 2 * ((min n m : ℕ) * h) ≤ S ^ 2 := by
    by_contra! hgt
    apply hlo
    have hmin : S ^ 2 / 2 ≤ (min n m : ℕ) * h := by linarith
    exact ⟨hmin.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hh.le),
      hmin.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hh.le)⟩
  refine (hermite_blocks_relative hh _ (mul_nonneg hA.le hM₀) hq.le h₁ hc
    (averageOp_norm hw hM hh) hu
    (fun m n hlo => ha hw hM hz hcoef n m hh (hl m n hlo)) f).trans_eq ?_
  ring

/-- A common relative constant for the unique bounded extension of the
Schwartz plane form. No intermediate radius is needed in this statement. -/
theorem angular_form_represented (hR : 0 ≤ R) (hRT : R < T) (hσ : critical < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ × ℝ → ℂ} {M : ℝ},
      Measurable w → (∀ p, ‖w p‖ ≤ M) →
      (∀ z : ℂ, ‖z‖ < T → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ M * exp (-σ * |(j : ℝ)|)) →
      ∀ {h : ℝ} (hh : 0 < h) {G : WaveSpace →L[ℂ] WaveSpace},
      Represents h (ridgeAverage w) G → ∀ f : WaveSpace,
      ‖inner ℂ f (G f)‖ ≤ C * M * quadratureTail hh R f := by
  obtain ⟨s, hs, hs'⟩ := exists_between hRT
  obtain ⟨C, hc, ha⟩ := angular_form_relative hR hs hs' hσ
  refine ⟨C, hc, ?_⟩
  intro w M hw hM hz hcoef h hh G hG f
  rw [hG.unique (averageOp_plane hw hM hh)]
  exact ha hw hM hz hcoef hh f

#print axioms angular_form_relative
#print axioms angular_form_represented

end Wigner.Strip.Interior
