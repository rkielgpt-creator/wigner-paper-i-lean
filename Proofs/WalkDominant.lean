module
public import WalkPositive

@[expose] public section

/-!
# Integrability of the planar walk exponential bound

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof in walk.tex 82-92 at 5460dd1c.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Set

/-- Completing the square bounds the weighted integrand by
`exp (x²/4) * exp (-t/2)` on the positive half-line. -/
theorem scaleLaw_exp_sqrt_integrable (x : ℝ) :
    Integrable (fun t => Real.exp (x * Real.sqrt (t / 2))) scaleLaw := by
  rw [scaleLaw, integrable_withDensity_iff (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have h := integrableOn_exp_mul_Ioi (show (-1 / 2 : ℝ) < 0 by norm_num) 0
  refine (h.integrable.const_mul (Real.exp (x ^ 2 / 4))).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  change 0 < t at ht
  rw [← Real.exp_add, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add,
    Real.exp_le_exp]
  linarith only [sq_nonneg (Real.sqrt (t / 2) - x / 2),
    Real.sq_sqrt (show 0 ≤ t / 2 by positivity)]

/-- The bound in the walk series suffices for integrability over the
scale and the center, regardless of the values at nonpositive scales. -/
theorem scalePoint_exp_integrable {K : Set ℂ} (hK : volume K = ENNReal.ofReal π)
    (x : ℝ) {F : ℝ × ℂ → ℝ} (hc : ContinuousOn F (Ioi (0 : ℝ) ×ˢ univ))
    (hb : ∀ p, 0 < p.1 → ‖F p‖ ≤ Real.exp (x * Real.sqrt (p.1 / 2))) :
    Integrable F (scaleLaw.prod (uniformPoint K)) := by
  let _ := uniformPoint_prob hK
  refine ((scaleLaw_exp_sqrt_integrable x).comp_fst (uniformPoint K)).mono' ?_ ?_
  · have hm : ∀ᵐ p ∂scaleLaw.prod (uniformPoint K), p ∈ Ioi (0 : ℝ) ×ˢ univ := by
      filter_upwards [scalePoint_ae_pos K] with p hp
      exact ⟨hp, mem_univ _⟩
    rw [← Measure.restrict_eq_self_of_ae_mem hm]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  · filter_upwards [scalePoint_ae_pos K] with p hp using hb p hp

#print axioms scaleLaw_exp_sqrt_integrable
#print axioms scalePoint_exp_integrable
end Wigner.Walk
