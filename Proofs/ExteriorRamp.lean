module
public import PoissonConvolution

@[expose] public section

/-!
The Abel-regularized filter away from the support of line data. A gap
of radius δ gives a bound 1/(π δ²) on the kernel for every damping
parameter. The limit is the negative inverse-square integral.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology

private def gapKernel (s y : ℝ) : ℂ :=
  (((s^2-y^2)/(π*(s^2+y^2)^2):ℝ):ℂ)

private theorem gapKernel_zero (y : ℝ) :
    gapKernel 0 y = (((-1)/(π*y^2):ℝ):ℂ) := by
  unfold gapKernel
  congr 1
  by_cases h : y = 0
  · simp [h]
  · have := pi_pos
    field_simp
    ring

theorem exterior_ramp_bound {δ y : ℝ} (hd : 0 < δ) (hy : δ ≤ |y|) (s : ℝ) :
    |(s^2-y^2)/(π*(s^2+y^2)^2)| ≤ 1/(π*δ^2) := by
  have h : δ^2 ≤ s^2+y^2 := by
    have := pow_le_pow_left₀ hd.le hy 2
    rw [sq_abs] at this
    exact le_trans this (le_add_of_nonneg_left (sq_nonneg _))
  have hp := lt_of_lt_of_le (show 0 < δ^2 by positivity) h
  rw [abs_div, abs_of_pos (show 0 < π*(s^2+y^2)^2 by positivity)]
  calc
    _ ≤ (s^2+y^2)/(π*(s^2+y^2)^2) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      rw [abs_sub_le_iff]
      constructor <;> nlinarith [sq_nonneg s, sq_nonneg y]
    _ = 1/(π*(s^2+y^2)) := by field_simp
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left h pi_pos.le)

private theorem gapKernel_meas {L : ℝ → ℂ} (hL : Integrable L) (x s : ℝ) :
    AEStronglyMeasurable (fun u => L u * gapKernel s (x-u)) volume := by
  have hm : Measurable (fun u => gapKernel s (x-u)) := by unfold gapKernel; fun_prop
  exact hL.aestronglyMeasurable.mul hm.aestronglyMeasurable

private theorem gapKernel_bound {L : ℝ → ℂ} {x δ : ℝ} (hd : 0 < δ)
    (hgap : ∀ u : ℝ, |x-u| < δ → L u = 0) (s u : ℝ) :
    ‖L u * gapKernel s (x-u)‖ ≤ ‖L u‖ * (1/(π*δ^2)) := by
  by_cases hu : |x-u| < δ
  · simp [hgap u hu]
  rw [norm_mul, gapKernel, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (exterior_ramp_bound hd (le_of_not_gt hu) s) (norm_nonneg _)

theorem exterior_ramp_integrable {L : ℝ → ℂ} (hL : Integrable L) {x δ : ℝ} (hd : 0 < δ)
    (hgap : ∀ u : ℝ, |x-u| < δ → L u = 0) :
    Integrable (fun u => L u * (((-1)/(π*(x-u)^2):ℝ):ℂ)) := by
  simp_rw [← gapKernel_zero]
  exact (hL.norm.mul_const _).mono' (gapKernel_meas hL x 0)
    (Eventually.of_forall (gapKernel_bound hd hgap 0))

theorem exterior_ramp {L : ℝ → ℂ} (hL : Integrable L) {x δ : ℝ} (hd : 0 < δ)
    (hgap : ∀ u : ℝ, |x-u| < δ → L u = 0) :
    Tendsto (fun s : ℝ => ∫ u : ℝ, L u * (((s^2-(x-u)^2)/(π*(s^2+(x-u)^2)^2):ℝ):ℂ))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ, L u * (((-1)/(π*(x-u)^2):ℝ):ℂ))) := by
  simp_rw [← gapKernel_zero]
  refine tendsto_integral_filter_of_dominated_convergence
    (F := fun s u => L u * gapKernel s (x-u)) (fun u => ‖L u‖ * (1/(π*δ^2)))
    (Eventually.of_forall (gapKernel_meas hL x))
    (Eventually.of_forall fun s => Eventually.of_forall (gapKernel_bound hd hgap s))
    (hL.norm.mul_const _) (Eventually.of_forall fun u => ?_)
  by_cases hu : |x-u| < δ
  · simp only [hgap u hu, zero_mul]
    exact tendsto_const_nhds
  have hy : x-u ≠ 0 := abs_pos.mp (lt_of_lt_of_le hd (le_of_not_gt hu))
  have hc : ContinuousAt (fun s => L u * gapKernel s (x-u)) 0 := by
    unfold gapKernel
    fun_prop (disch := positivity)
  exact hc.continuousWithinAt

#print axioms exterior_ramp_bound
#print axioms exterior_ramp_integrable
#print axioms exterior_ramp
end Wigner.Fock
