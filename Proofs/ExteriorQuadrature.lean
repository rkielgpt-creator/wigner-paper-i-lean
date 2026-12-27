module
public import ExteriorGaussian

@[expose] public section

/-! The trimmed multiplier bound on the actual rotated wave. -/
noncomputable section
namespace Wigner.Oval
open MeasureTheory Real Wigner.Fock

theorem wave_mass (u : WaveSpace) : (∫ s, ‖u s‖^2) = ‖u‖^2 := by
  have he : inner ℂ u u = (‖u‖ : ℂ)^2 := inner_self_eq_norm_sq_to_K u
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_pow, ← he, L2.inner_def]
  apply integral_congr_ae
  filter_upwards with s
  rw [RCLike.inner_apply, Complex.mul_conj', Complex.ofReal_pow]

theorem blur_abs {j : ℝ → ℝ} {M h : ℝ} (hh : 0 < h) (hj : Measurable j)
    (hb : ∀ x, |j x| ≤ M) (s : ℝ) : |blur h j s| ≤ M := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ t, heat h t * M := by
      refine integral_mono (blur_integrable hh hj hb s).norm ((heat_integrable hh).mul_const M) ?_
      intro t
      simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos hh t)]
      exact mul_le_mul_of_nonneg_left (hb _) (heat_pos hh t).le
    _ = _ := by rw [integral_mul_const, heat_mass hh, one_mul]

/-- The untrimmed multiplier may be unbounded. -/
theorem exterior_wave {j α v : ℝ → ℝ} {M h d η B : ℝ}
    (hh : 0 < h) (hd : 0 < d) (hη : 2*d ≤ η) (hB : 0 ≤ B) (hdB : B*d ≤ 1/4)
    (hj : Measurable j) (hb : ∀ x, |j x| ≤ M)
    (hv : ∀ x y, v y ≤ v x + |x-y|)
    (hl : ∀ x y, j y ≤ j x + B*|x-y|)
    (hz : ∀ x, v x ≤ η → j x = 0)
    (ha : ∀ x, 0 ≤ α x) (hr : ∀ x, d < v x → j x + 1/4 ≤ α x)
    (θ : ℝ) (f : WaveSpace)
    (hi : Integrable (fun s => α s * ‖oscillatorRotation hh θ f s‖^2)) :
    (∫ s, blur h j s * ‖oscillatorRotation hh θ f s‖^2) ≤
      (∫ s, α s * ‖oscillatorRotation hh θ f s‖^2) +
        M * √2 * exp (-(d^2/2)/h) * ‖f‖^2 := by
  let u := oscillatorRotation hh θ f
  let e := M * √2 * exp (-(d^2/2)/h)
  have hp (s : ℝ) : blur h j s ≤ α s + e := by
    apply blur_le hh hd hj hb (ha s)
    intro t ht
    have he : |s-(s-t)| < d := by simpa using ht
    rcases le_or_gt (v s) d with hs | hs
    · rw [hz _ (by linarith [hv s (s-t)])]
      exact ha s
    · linarith [hl s (s-t), hr s hs, mul_le_mul_of_nonneg_left he.le hB]
  have hmass : Integrable (fun s => ‖u s‖^2) :=
    (Lp.memLp u).integrable_norm_pow (p := 2) (by decide)
  have hlhs := hmass.bdd_mul (blur_measurable hj h).aestronglyMeasurable
    (Filter.Eventually.of_forall fun s => by
      rw [Real.norm_eq_abs]
      exact blur_abs hh hj hb s)
  have hn : ‖u‖ = ‖f‖ := (oscillatorRotation hh θ).norm_map _
  calc
    _ ≤ ∫ s, α s * ‖u s‖^2 + e * ‖u s‖^2 := by
      refine integral_mono hlhs (hi.add (hmass.const_mul e)) ?_
      intro s
      simpa only [add_mul] using mul_le_mul_of_nonneg_right (hp s) (sq_nonneg ‖u s‖)
    _ = _ := by rw [integral_add hi (hmass.const_mul e), integral_const_mul, wave_mass, hn]

#print axioms exterior_wave
end Wigner.Oval
