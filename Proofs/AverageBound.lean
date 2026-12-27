module
public import MeasurableChord

@[expose] public section

/-! The diagonal estimate for a bounded multiplier on rotated Schwartz waves. -/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped SchwartzMap

variable {w : ℝ × ℝ → ℂ} {M h : ℝ}

/-- Rotation preserves the full mass of the diagonal quadrature. -/
theorem diagonal_line_mass (hh : 0 < h) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    (∫ x, ‖rotatedProduct hh t f f x‖) = ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  let u := rotatedWave hh t f
  have he : inner ℂ u u = (‖u‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K u
  have hn : ‖u‖ = ‖f.toLp 2 (volume : Measure ℝ)‖ := (oscillatorRotation hh t).norm_map _
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, ← hn, Complex.ofReal_pow, ← he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with x
  change (‖u x * (starRingEnd ℂ) (u x)‖ : ℂ) = inner ℂ (u x) (u x)
  rw [norm_mul, RCLike.inner_apply, Complex.mul_conj']
  simp [sq]

/-- Absolute line mass is bounded uniformly in the direction. -/
theorem diagonal_line_bound (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ M)
    (hh : 0 < h) (f : 𝓢(ℝ, ℂ)) (t : ℝ) :
    Integrable (fun x => w (t,x) * rotatedProduct hh t f f x) ∧
    (∫ x, ‖w (t,x) * rotatedProduct hh t f f x‖) ≤
      M * ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  have hi : Integrable (rotatedProduct hh t f f) := by
    unfold rotatedProduct
    simpa only [RCLike.inner_apply] using
      L2.integrable_inner (𝕜 := ℂ) (rotatedWave hh t f) (rotatedWave hh t f)
  have hm : Measurable (fun x => w (t,x)) :=
    hw.comp (measurable_const.prodMk measurable_id)
  have hp := hi.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall fun x => hb (t,x))
  refine ⟨hp, ?_⟩
  rw [← diagonal_line_mass hh f t, ← integral_const_mul]
  apply integral_mono hp.norm (hi.norm.const_mul M)
  intro x
  dsimp only
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hb (t,x)) (norm_nonneg _)

/-- The normalized angular average has the same constant as each line. -/
theorem average_bound (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ M)
    (hh : 0 < h) (f : 𝓢(ℝ, ℂ)) :
    |(2 * π)⁻¹ * (∫ t in Ioo (-π) π, ∫ x, w (t,x) * rotatedProduct hh t f f x).re| ≤
      M * ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
  let C := M * ‖f.toLp 2 (volume : Measure ℝ)‖ ^ 2
  let A := fun t => ∫ x, w (t,x) * rotatedProduct hh t f f x
  have hi : IntegrableOn (fun _ => C) (Ioo (-π) π) := integrableOn_const
  have ha (t : ℝ) : ‖A t‖ ≤ C :=
    (norm_integral_le_integral_norm _).trans (diagonal_line_bound hw hb hh f t).2
  have hA : ‖∫ t in Ioo (-π) π, A t‖ ≤ (2 * π) * C := by
    refine (norm_integral_le_of_norm_le hi (Eventually.of_forall ha)).trans_eq ?_
    rw [setIntegral_const, Real.volume_real_Ioo, max_eq_left (by linarith [pi_pos]),
      smul_eq_mul]
    ring
  have hπ : 0 < 2 * π := by positivity
  rw [abs_mul, abs_of_pos (inv_pos.mpr hπ), inv_mul_le_iff₀ hπ]
  exact (Complex.abs_re_le_norm _).trans hA

#print axioms diagonal_line_mass
#print axioms diagonal_line_bound
#print axioms average_bound

end Wigner.Strip.Interior
