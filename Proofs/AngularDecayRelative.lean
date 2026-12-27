module
public import AngularDecayIntegral
public import HermiteAllModes

@[expose] public section

/-!
Relative entry estimate for the block with at least one low index.
The positive action gap absorbs the factor min h 1 in the two physical
tail bounds. The constants are common to all positive scales and symbols.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Wigner.Fock

private lemma gap_absorb {δ h : ℝ} (hδ : 0 < δ) (hh : 0 < h) :
    min δ 1 * exp (-δ / h) ≤ min h 1 := by
  rcases le_total h 1 with h₁ | h₁
  · rw [min_eq_left h₁, neg_div, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _), mul_comm h]
    refine (min_le_left _ _).trans ?_
    rw [← div_le_iff₀ hh]
    linarith only [Real.add_one_le_exp (δ / h)]
  · rw [min_eq_right h₁]
    exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) hh.le))).trans (min_le_right _ _)

private lemma action_absorb {A B u v c h δ : ℝ} (hc : 0 < c) (hh : 0 < h) (hd : 0 < δ)
    (hu : c * min h 1 * exp (-A / h) ≤ u) (hv : c * min h 1 * exp (-B / h) ≤ v) :
    exp (-((A + B) / 2 + δ) / h) ≤ (c * min δ 1)⁻¹ * √(u * v) := by
  have hu₀ : 0 ≤ u := le_trans (by positivity) hu
  have hv₀ : 0 ≤ v := le_trans (by positivity) hv
  have hs : c * min h 1 * exp (-((A + B) / 2) / h) ≤ √(u * v) := by
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    refine le_trans (le_of_eq ?_) (mul_le_mul hu hv (by positivity) hu₀)
    rw [mul_pow, sq (exp _), ← exp_add,
      show -((A + B) / 2) / h + -((A + B) / 2) / h = -A / h + -B / h by ring, exp_add]
    ring
  rw [le_inv_mul_iff₀ (by positivity), neg_add, add_div, Real.exp_add]
  apply le_trans _ hs
  have hg := mul_le_mul_of_nonneg_left (gap_absorb hd hh)
    (show 0 ≤ c * exp (-((A + B) / 2) / h) by positivity)
  linarith only [hg]

/-- The true Hermite matrix entry relative to the geometric mean of the
two exterior masses. The common constant depends only on R, S, T and σ.
R is the tail threshold, S the intermediate radius, and T the radius on
which the symbol vanishes. -/
theorem angular_matrix_relative {R S T σ : ℝ}
    (hR : 0 ≤ R) (hRS : R < S) (hST : S < T) (hσ : critical < σ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {w : ℝ × ℝ → ℂ} {M L : ℝ} (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M),
      (∀ z : ℂ, ‖z‖ < T → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ L * exp (-σ * |(j : ℝ)|)) →
      ∀ (n m : ℕ) {h : ℝ} (hh : 0 < h), 2 * ((min n m : ℕ) * h) ≤ S ^ 2 →
      ‖inner ℂ (hermiteLp hh m) (averageOp hw hM hh (hermiteLp hh n))‖ ≤
        C * L * exp (-(σ - critical)) ^ ((n : ℤ) - m).natAbs *
          √(hermiteTail h n R * hermiteTail h m R) := by
  have hS := hR.trans_lt hRS
  have hT := hS.trans hST
  obtain ⟨C, δ, hC, hδ, hg⟩ :=
    angular_matrix_gain (sq_nonneg S) ((sq_lt_sq₀ hS.le hT.le).mpr hST) hσ
  obtain ⟨c, hc, ht⟩ := hermite_tail_global hR hRS
  refine ⟨C * (c * min δ 1)⁻¹, by positivity, ?_⟩
  intro w M L hw hM hz ha n m h hh hcut
  have hz' (z : ℂ) (h : ‖z‖ ^ 2 < T ^ 2) : ridgeAverage w z = 0 :=
    hz z ((sq_lt_sq₀ (norm_nonneg _) hT.le).mp h)
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (ha 0 0)
  refine (hg hw hM hz' ha n m hh hcut).trans ?_
  have hpair := action_absorb hc hh hδ (ht h n hh).2 (ht h m hh).2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpair
    (show 0 ≤ C * L by positivity))
    (show 0 ≤ exp (-(σ - critical)) ^ ((n : ℤ) - m).natAbs by positivity)).trans_eq ?_
  ring

#print axioms angular_matrix_relative

end Wigner.Strip.Interior
