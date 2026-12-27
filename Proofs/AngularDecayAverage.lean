module
public import AngularDecayContour
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

@[expose] public section

/-!
The real change of angle and Fubini step in bp:angular.
After translation, each slice samples a single real argument ρ cos ψ.
The continuation may be chosen separately for every such argument.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock

variable {w : ℝ × ℝ → ℂ} {σ M : ℝ}

private lemma average_translate {u : ℝ → ℂ} (hp : Function.Periodic u (2 * π)) (t : ℝ) :
    (∫ s in Ioo (-π) π, u s) = ∫ ψ in Ioo (-π) π, u (t + ψ) := by
  have hπ : -π ≤ π := by linarith [pi_pos]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hπ,
    intervalIntegral.integral_comp_add_left]
  have h := hp.intervalIntegral_add_eq (-π) (t + -π)
  rw [show -π + 2 * π = π by ring, show t + -π + 2 * π = t + π by ring] at h
  exact h

theorem lineProjection_polar_add (ρ t ψ : ℝ) :
    lineProjection (t + ψ) (Complex.polarCoord.symm (ρ, t)) = ρ * cos ψ := by
  simp only [lineProjection, Complex.polarCoord_symm_apply, Real.cos_add, Real.sin_add,
    Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  linear_combination ρ * cos ψ * Real.cos_sq_add_sin_sq t

/-- Replace the physical direction by the sum of the polar angle and an
independent real angle, before making any complex shift. -/
theorem ridgeAverage_polar
    (hp : ∀ x, Function.Periodic (fun t => w (t, x)) (2 * π)) (ρ t : ℝ) :
    ridgeAverage w (Complex.polarCoord.symm (ρ, t)) =
      (2 * (π : ℂ))⁻¹ * ∫ ψ in Ioo (-π) π, w (t + ψ, ρ * cos ψ) := by
  let z := Complex.polarCoord.symm (ρ, t)
  have hu : Function.Periodic (fun s => w (s, lineProjection s z)) (2 * π) := by
    intro s
    simp only [lineProjection, Real.cos_add_two_pi, Real.sin_add_two_pi]
    exact hp _ s
  unfold ridgeAverage
  rw [average_translate hu t]
  simp only [z, lineProjection_polar_add]

/-- The coefficient is a real average of one-dimensional coefficients.
Bounded joint measurability is enough for the exchange. -/
theorem angularCoeff_ridgeAverage (hw : Measurable w) (hb : ∀ p, ‖w p‖ ≤ M)
    (hp : ∀ x, Function.Periodic (fun t => w (t, x)) (2 * π)) (ρ : ℝ) (j : ℤ) :
    angularCoeff (ridgeAverage w) ρ j =
      (2 * (π : ℂ))⁻¹ * ∫ ψ in Ioo (-π) π,
        (2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π,
          Complex.exp (-(j : ℂ) * t * Complex.I) * w (t + ψ, ρ * cos ψ) := by
  let F (t ψ : ℝ) := Complex.exp (-(j : ℂ) * t * Complex.I) * w (t + ψ, ρ * cos ψ)
  have hm : Measurable (Function.uncurry F) := by
    have hc : Continuous (fun p : ℝ × ℝ => (p.1 + p.2, ρ * cos p.2)) := by fun_prop
    exact Measurable.mul (by fun_prop) (hw.comp hc.measurable)
  have hi : Integrable (Function.uncurry F)
      ((volume.restrict (Ioo (-π) π)).prod (volume.restrict (Ioo (-π) π))) := by
    refine (integrable_const M).mono' hm.aestronglyMeasurable ?_
    filter_upwards with p
    simpa only [F, Function.uncurry, norm_mul, norm_angular_phase, Complex.ofReal_im,
      mul_zero, Real.exp_zero, one_mul] using
      hb (p.1 + p.2, ρ * cos p.2)
  have he (t : ℝ) : Complex.exp (-(j : ℂ) * t * Complex.I) *
      ((2 * (π : ℂ))⁻¹ * ∫ ψ in Ioo (-π) π, w (t + ψ, ρ * cos ψ)) =
      (2 * (π : ℂ))⁻¹ * ∫ ψ in Ioo (-π) π, F t ψ := by
    unfold F
    rw [integral_const_mul, mul_left_comm]
  unfold angularCoeff
  simp_rw [ridgeAverage_polar hp, he]
  rw [integral_const_mul, integral_const_mul, integral_integral_swap hi]

/-- Uniform decay on every circle. No joint measurability is imposed on
the family of holomorphic extensions. -/
theorem angularCoeff_ridgeAverage_bound (hσ : 0 ≤ σ) (hw : Measurable w)
    (hp : ∀ x, Function.Periodic (fun t => w (t, x)) (2 * π))
    (he : ∀ x : ℝ, ∃ f : ℂ → ℂ, AnalyticOnNhd ℂ f (angleBand σ) ∧
      (∀ t : ℝ, f t = w (t, x)) ∧ ∀ z ∈ angleBand σ, ‖f z‖ ≤ M)
    (ρ : ℝ) (j : ℤ) :
    ‖angularCoeff (ridgeAverage w) ρ j‖ ≤ M * exp (-σ * |(j : ℝ)|) := by
  have hb (p : ℝ × ℝ) : ‖w p‖ ≤ M := by
    obtain ⟨t, x⟩ := p
    obtain ⟨f, _, hfw, hfb⟩ := he x
    rw [← hfw]
    exact hfb _ (by simpa [angleBand] using hσ)
  rw [angularCoeff_ridgeAverage hw hb hp]
  apply norm_angular_average_le
  intro ψ
  obtain ⟨f, hf, heq, hbound⟩ := he (ρ * cos ψ)
  have hwf (t : ℝ) : w (t + ψ, ρ * cos ψ) = f (t + (ψ : ℂ)) := by
    rw [← heq, Complex.ofReal_add]
  have hfp : Function.Periodic (fun t : ℝ => f (t + (ψ : ℂ))) (2 * π) := by
    intro t
    simp only [← hwf]
    rw [add_right_comm]
    exact hp _ _
  simp_rw [hwf]
  exact angular_contour_bound hσ (analytic_angleBand_add hf ψ) hfp
    (fun _ hz => hbound _ (angleBand_add hz ψ)) j

#print axioms ridgeAverage_polar
#print axioms angularCoeff_ridgeAverage
#print axioms angularCoeff_ridgeAverage_bound

end Wigner.Strip.Interior
