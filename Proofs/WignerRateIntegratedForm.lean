module
public import WignerRateIntegratedBlocks
public import StripOperator

@[expose] public section

/-!
Paper I p.31. The low matrix block is controlled by the angular bound,
the high block by the actual operator norm. Hermite expansion yields the
original exterior quadrature plus the added scalar identity.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Wigner.Fock

variable {R S T v σ g : ℝ}

/-- The relative bound is uniform on every physical L² state, at all
positive Planck parameters. S is an intermediate radius. -/
theorem rate_angular_form_relative (hR : 1 ≤ R) (hRS : R < S) (hST : S < T)
    (hv : 0 < v) (hvc : v < critical) (hσ : v < σ) (hg : g < Wigner.Fock.Rate.gamma v) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w : ℝ × ℝ → ℂ} {M : ℝ} (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M),
      (∀ z : ℂ, ‖z‖ < T → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ M * exp (-σ * |(j : ℝ)|)) →
      ∀ {h : ℝ} (hh : 0 < h) (f : WaveSpace),
      ‖inner ℂ f (averageOp hw hM hh f)‖ ≤ C * M * rateQuadrature hh g R f := by
  obtain ⟨A, hA, ha⟩ := rate_angular_matrix_relative hR hRS hST hv hvc hσ hg
  obtain ⟨c, hc, ht⟩ := hermite_tail_high (zero_le_one.trans hR) hRS
  let q := exp (-(σ-v))
  have hq : 0 < q := exp_pos _
  have h₁ : q < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (sub_pos.mpr hσ))
  have hq' := sub_pos.mpr h₁
  refine ⟨A * (2 * (1 - q)⁻¹) + c⁻¹, by positivity, ?_⟩
  intro w M hw hM hz hcoef h hh f
  have hM₀ := (norm_nonneg _).trans (hM (0, 0))
  let p (n : ℕ) := S ^ 2 / 2 ≤ n * h
  have hu (n : ℕ) (hn : p n) : c ≤ rateTail h g R n := by
    unfold rateTail
    exact (ht h n hh (Or.inl hn)).trans (le_add_of_nonneg_right (exp_pos _).le)
  have hl (m n : ℕ) (hlo : ¬(p m ∧ p n)) : 2 * ((min n m : ℕ) * h) ≤ S ^ 2 := by
    by_contra! hgt
    apply hlo
    have hmin : S ^ 2 / 2 ≤ (min n m : ℕ) * h := by linarith
    exact ⟨hmin.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_right _ _)) hh.le),
      hmin.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hh.le)⟩
  refine (rate_hermite_blocks_relative hh _ (mul_nonneg hA.le hM₀) hq.le h₁ hc
    (averageOp_norm hw hM hh) hu
    (fun m n hlo => ha hw hM hz hcoef n m hh (hl m n hlo)) f).trans_eq ?_
  ring

/-- A common relative constant for the unique bounded extension of the
Schwartz plane form. No intermediate radius is needed in this statement. -/
theorem rate_angular_form_represented (hR : 1 ≤ R) (hRT : R < T)
    (hv : 0 < v) (hvc : v < critical) (hσ : v < σ) (hg : g < Wigner.Fock.Rate.gamma v) :
    ∃ C : ℝ, 0 < C ∧ ∀ {w : ℝ × ℝ → ℂ} {M : ℝ},
      Measurable w → (∀ p, ‖w p‖ ≤ M) →
      (∀ z : ℂ, ‖z‖ < T → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ M * exp (-σ * |(j : ℝ)|)) →
      ∀ {h : ℝ} (hh : 0 < h) {G : WaveSpace →L[ℂ] WaveSpace},
      Represents h (ridgeAverage w) G → ∀ f : WaveSpace,
      ‖inner ℂ f (G f)‖ ≤ C * M * rateQuadrature hh g R f := by
  obtain ⟨s, hs, hs'⟩ := exists_between hRT
  obtain ⟨C, hc, ha⟩ := rate_angular_form_relative hR hs hs' hv hvc hσ hg
  refine ⟨C, hc, ?_⟩
  intro w M hw hM hz hcoef h hh G hG f
  rw [hG.unique (averageOp_plane hw hM hh)]
  exact ha hw hM hz hcoef hh f

#print axioms rate_angular_form_relative
#print axioms rate_angular_form_represented

end Wigner.Strip.Interior
