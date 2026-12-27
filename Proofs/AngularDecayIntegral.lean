module
public import AngularDecayGain

@[expose] public section

/-!
Integration of the angular gain for the actual averaged operator.
All constants are independent of the symbol, the pair of Hermite
indices and the positive Planck parameter.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Wigner.Fock

variable {W σ h D L ρ : ℝ} {f : ℂ → ℂ}

theorem angularCoeff_zero_of_disk (hz : ∀ z : ℂ, ‖z‖ ^ 2 < W → f z = 0) (hr : ρ ^ 2 < W)
    (j : ℤ) : angularCoeff f ρ j = 0 := by
  have he (t : ℝ) : f (Complex.polarCoord.symm (ρ, t)) = 0 :=
    hz _ (by simpa only [Complex.norm_polarCoord_symm, sq_abs] using hr)
  simp only [angularCoeff, he, mul_zero, integral_zero]

private lemma coeff_decay_power (j : ℤ) :
    exp (-σ * |(j : ℝ)|) = exp (-σ) ^ j.natAbs := by
  rw [← Real.exp_natCast_mul, Nat.cast_natAbs, Int.cast_abs, mul_comm]

private theorem density_estimate {n m : ℕ} {P κ : ℝ}
    (hh : 0 < h) (hd : 0 < D) (hL : 0 ≤ L) (hp : 0 ≤ P) (hr : 0 < ρ)
    (hz : ∀ z : ℂ, ‖z‖ ^ 2 < W → f z = 0)
    (ha : ∀ r : ℝ, ∀ j : ℤ, ‖angularCoeff f r j‖ ≤ L * exp (-σ * |(j : ℝ)|))
    (hg : W ≤ ρ ^ 2 →
      D * ‖cross h ρ n m‖ * exp (-σ) ^ ((n : ℤ) - m).natAbs ≤
        (π * h)⁻¹ * P * exp (-(κ / h) * ρ ^ 2)) :
    ‖modeDensity f h n m ρ‖ ≤
      L * P / (D * (π * h)) * (2 * π * ρ * exp (-(κ / h) * ρ ^ 2)) := by
  rcases lt_or_ge (ρ ^ 2) W with hlt | hge
  · rw [modeDensity, angularCoeff_zero_of_disk hz hlt, zero_mul, mul_zero, norm_zero]
    positivity
  have hc := ha ρ ((n : ℤ) - m)
  rw [coeff_decay_power] at hc
  have hnorm : ‖2 * (π : ℂ) * ρ‖ = 2 * π * ρ := by
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg pi_pos.le, Real.norm_of_nonneg hr.le]
  rw [modeDensity, norm_mul, hnorm, norm_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)) (by positivity)).trans ?_
  have he := mul_le_mul_of_nonneg_left (hg hge)
    (show 0 ≤ 2 * π * ρ * L / D by positivity)
  convert he using 1 <;> field_simp

/-- The action-weighted matrix estimate including both orders of Hermite
indices and the vacuum. V and W are squared radii. -/
theorem angular_matrix_gain {V : ℝ} (hV : 0 ≤ V) (hVW : V < W) (hσ : critical < σ) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧
      ∀ {w : ℝ × ℝ → ℂ} {M L : ℝ} (hw : Measurable w) (hM : ∀ p, ‖w p‖ ≤ M),
      (∀ z : ℂ, ‖z‖ ^ 2 < W → ridgeAverage w z = 0) →
      (∀ ρ : ℝ, ∀ j : ℤ, ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ L * exp (-σ * |(j : ℝ)|)) →
      ∀ (n m : ℕ) {h : ℝ} (hh : 0 < h), 2 * ((min n m : ℕ) * h) ≤ V →
      ‖inner ℂ (hermiteLp hh m) (averageOp hw hM hh (hermiteLp hh n))‖ ≤
        C * L * exp (-((cost V (n*h) + cost V (m*h)) / 2 + δ) / h) *
          exp (-(σ - critical)) ^ ((n : ℤ) - m).natAbs := by
  obtain ⟨D, δ, κ, hD, hδ, hκ, hg⟩ := symmetric_cross_gain hV hVW hσ
  refine ⟨(D * κ)⁻¹, δ, by positivity, hδ, ?_⟩
  intro w M L hw hM hz ha n m h hh hcut
  have hL : 0 ≤ L := by simpa using (norm_nonneg _).trans (ha 0 0)
  let P := exp (-((cost V (n*h) + cost V (m*h)) / 2 + δ) / h) *
    exp (-(σ - critical)) ^ ((n : ℤ) - m).natAbs
  have hP : 0 ≤ P := by unfold P; positivity
  let G (r : ℝ) := 2 * π * r * exp (-(κ / h) * r ^ 2)
  have hG : (∫ r in Ioi (0 : ℝ), G r) = π * (κ / h)⁻¹ := by
    simpa [G] using radial_moment (show 0 < κ / h by positivity) 0
  have hi : IntegrableOn G (Ioi 0) := Integrable.of_integral_ne_zero (by rw [hG]; positivity)
  rw [averageOp_angular hw hM hh n m]
  refine (norm_integral_le_of_norm_le (hi.const_mul (L * P / (D * (π * h)))) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with r hr
    apply density_estimate hh hD hL hP hr hz ha
    intro hW
    have hn : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have ht := hg n m h (r : ℂ) hh hcut (by rwa [hn])
    rw [hn, mul_assoc (π * h)⁻¹] at ht
    exact ht
  · rw [integral_const_mul, hG]
    unfold P
    field_simp

#print axioms angularCoeff_zero_of_disk
#print axioms angular_matrix_gain

end Wigner.Strip.Interior
