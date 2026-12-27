module
public import RidgeAssembly

@[expose] public section

/-! Identification of the weak integral with the physical plane symbol. -/
noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Wigner.Fock
open scoped SchwartzMap

variable {w : ℝ × ℝ → ℂ} (hw : Measurable w) {M : ℝ} (hM : ∀ p, ‖w p‖ ≤ M)
  {h : ℝ} (hh : 0 < h)

theorem averageOp_plane (f g : 𝓢(ℝ, ℂ)) :
    inner ℂ (g.toLp 2) (averageOp hw hM hh (f.toLp 2)) =
      ∫ z : ℂ, ridgeAverage w z * wigner h f g z.re z.im := by
  let W := wignerLp h (f.toLp 2) (g.toLp 2)
  let μ := volume.restrict (Ioo (-π) π)
  let F (t : ℝ) (z : ℂ) := w (t, lineProjection t z) * W z
  have hm : Continuous (fun p : ℝ × ℂ => (p.1, lineProjection p.1 p.2)) := by
    unfold lineProjection
    fun_prop
  have hW : Integrable W := plane_wigner_integrable hh f g
  have hi : Integrable (Function.uncurry F) (μ.prod volume) := by
    apply ((hW.comp_snd μ).norm.const_mul M).mono'
    · exact (hw.comp hm.measurable).aestronglyMeasurable.mul hW.aestronglyMeasurable.comp_snd
    filter_upwards with p
    simp only [Function.uncurry, F, norm_mul]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  rw [averageOp_inner]
  simp only [directionOp, ridgeOperator_plane, ← wignerLp_schwartz]
  refine (congrArg (fun u => (2 * (π : ℂ))⁻¹ * u) (integral_integral_swap hi)).trans ?_
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold F ridgeAverage
  rw [integral_mul_const, mul_assoc]

#print axioms averageOp_plane
end Wigner.Strip.Interior
