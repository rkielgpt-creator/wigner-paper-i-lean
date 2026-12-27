module
public import CarrierDominant
public import CarrierLaplace
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section

/-! Lemma 3.3. Holomorphic continuation of the lower Cauchy integral
on a disk whose radius is uniform in the test function.
We work with the unnormalized kernel to remove the apparent singularity
at L = 0, then bound its derivative on a smaller disk by Cauchy's estimate. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology Metric

theorem rawH_analytic_integral {h : ℝ → ℂ} {x₀ ρ : ℝ} {b : ℝ → ℝ}
    (hm : Measurable h) (hi : Integrable h)
    (hb : IntegrableOn b (Ioi 0))
    (hbd : ∀ L : ℝ, 0 < L → ∀ z : ℂ, ‖z-(x₀:ℂ)‖ < ρ → ‖rawH h L z‖ ≤ b L) :
    DifferentiableOn ℂ (fun z => ∫ L : ℝ in Ioi 0, rawH h L z) (ball (x₀:ℂ) ρ) := by
  intro z hz
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (w : ℂ) (L : ℝ) := rawH h L w
  let D (w : ℂ) (L : ℝ) := deriv (rawH h L) w
  have hL : ∀ᵐ L : ℝ ∂μ, 0 < L := ae_restrict_mem measurableSet_Ioi
  have hFm (w : ℂ) : AEStronglyMeasurable (F w) μ := (rawH_measurable hm w).aestronglyMeasurable
  have hDm : AEStronglyMeasurable (D z) μ := by
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[≠] (0:ℂ))
      (f := fun t L => t⁻¹ • (F (z+t) L - F z L))
    · intro t
      exact ((hFm (z+t)).sub (hFm z)).const_smul (t⁻¹ : ℂ)
    · filter_upwards [hL] with L hp
      exact ((rawH_entire hp hi z).hasDerivAt).tendsto_slope_zero
  let δ := (ρ - dist z (x₀:ℂ))/2
  have hδ : 0 < δ := half_pos (sub_pos.mpr (mem_ball.mp hz))
  have hb' : Integrable b μ := hb
  have hInt : Integrable (F z) μ := by
    apply hb'.mono' (hFm z)
    filter_upwards [hL] with L hp
    exact hbd L hp z (by rwa [mem_ball, dist_eq_norm] at hz)
  apply DifferentiableAt.differentiableWithinAt
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (ball_mem_nhds z hδ) (Eventually.of_forall hFm) hInt hDm ?_
    (hb'.div_const δ) ?_).2.differentiableAt
  · filter_upwards [hL] with L hp
    intro w hw
    apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hδ
      (rawH_entire hp hi).diffContOnCl
    intro u hu
    apply hbd L hp u
    rw [← dist_eq_norm]
    have h₁ := dist_triangle u w (x₀:ℂ)
    have h₂ := dist_triangle w z (x₀:ℂ)
    have h₃ := mem_sphere.mp hu
    have h₄ := mem_ball.mp hw
    dsimp [δ] at h₃ h₄
    linarith
  · filter_upwards [hL] with L hp
    intro w _
    exact (rawH_entire hp hi w).hasDerivAt

#print axioms rawH_analytic_integral
end Wigner.NegativeCorrection
