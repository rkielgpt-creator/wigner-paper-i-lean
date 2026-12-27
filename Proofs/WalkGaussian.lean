module
public import FockCoefficient

@[expose] public section

/-!
# Gaussian mass at an interior point

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 93-98 at d453a6b7. We use the planar Gaussian integral
from FockCoefficient twice to estimate the mass outside an interior ball.
-/

noncomputable section
namespace Wigner.Walk

open Wigner.Fock Real Metric MeasureTheory Filter
open scoped Topology

private theorem gaussian_integrable {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Integrable (fun w : ℂ => exp (-t * ‖w - z‖ ^ 2)) := by
  apply Integrable.of_integral_ne_zero
  rw [translated_gaussian ht]
  exact (div_pos pi_pos ht).ne'

/-- Outside the ball, one half of the exponential gives uniform decay and
the other half is integrable on the entire plane. -/
private theorem gaussian_compl_le {K : Set ℂ} (hk : MeasurableSet K)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hb : ball z r ⊆ K) {t : ℝ} (ht : 0 < t) :
    t / π * (∫ w in Kᶜ, exp (-t * ‖w - z‖ ^ 2)) ≤ 2 * exp (-(t * (r ^ 2 / 2))) := by
  let c := exp (-(t * (r ^ 2 / 2)))
  have hc : 0 < c := exp_pos _
  have hh := half_pos ht
  have hi := (gaussian_integrable hh z).const_mul c
  have h :
      (∫ w in Kᶜ, exp (-t * ‖w - z‖ ^ 2)) ≤ ∫ w : ℂ, c * exp (-(t / 2) * ‖w - z‖ ^ 2) := by
    refine le_trans ?_ (setIntegral_le_integral (s := Kᶜ) hi
      (ae_of_all _ fun w => mul_nonneg hc.le (exp_pos _).le))
    refine setIntegral_mono_on (gaussian_integrable ht z).integrableOn hi.integrableOn
      hk.compl ?_
    intro w hw
    have hdist : r ≤ ‖w - z‖ := by
      rw [← dist_eq_norm_sub]
      exact le_of_not_gt fun hlt => hw (hb (mem_ball.mpr hlt))
    unfold c
    rw [← exp_add, exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_left ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr hdist) ht.le]
  rw [integral_const_mul, translated_gaussian hh] at h
  refine (mul_le_mul_of_nonneg_left h (div_pos ht pi_pos).le).trans_eq ?_
  change t / π * (c * (π / (t / 2))) = 2 * c
  field_simp

/-- The normalized Gaussian centered at an interior point puts asymptotically
all its mass in the compact set. -/
theorem interior_gaussian {K : Set ℂ} (hk : IsCompact K) {z : ℂ} (hz : z ∈ interior K) :
    Tendsto (fun t : ℝ => t / Real.pi * ∫ w in K, Real.exp (-t * ‖w-z‖^2)) atTop (𝓝 1) := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  have hdecay : Tendsto (fun t : ℝ => 2 * exp (-(t * (r ^ 2 / 2)))) atTop (𝓝 0) := by
    have h : Tendsto (fun t : ℝ => t * (r ^ 2 / 2)) atTop atTop :=
      tendsto_id.atTop_mul_const (by positivity)
    simpa only [Function.comp_def, mul_zero] using
      (tendsto_exp_neg_atTop_nhds_zero.comp h).const_mul 2
  have htail : Tendsto (fun t : ℝ => t / π * ∫ w in Kᶜ, exp (-t * ‖w - z‖ ^ 2))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdecay ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact mul_nonneg (div_pos ht pi_pos).le (integral_nonneg fun _ => (exp_pos _).le)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact gaussian_compl_le hk.measurableSet hr hb ht
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub htail
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [sub_eq_iff_eq_add, ← mul_add, integral_add_compl hk.measurableSet
    (gaussian_integrable ht z), translated_gaussian ht]
  field_simp

#print axioms interior_gaussian

end Wigner.Walk
