module
public import OpposingDefectRadial

@[expose] public section
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Set Filter Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingCutoff
open scoped InnerProductSpace Topology Real ComplexConjugate ContDiff Interval
open Real
namespace Defect

variable {ρ : ℝ}

/-- Unscaled output near 4 has width ρ², cancelling the 1/ρ height. -/
theorem density_sq (hr : 0 < ρ) :
    Integrable (fun U => (density ρ U)^2) ∧ (∫ U, (density ρ U)^2) ≤ π := by
  let t := (ρ^2)⁻¹
  let H (U : ℝ) := t * (1 + (t*(4-U))^2)⁻¹
  have ht : 0 < t := by unfold t; positivity
  have hi : Integrable H :=
    ((integrable_inv_one_add_mul_sq ht.ne').comp_sub_left 4).const_mul t
  have he : (∫ U, H U) = π := by
    unfold H
    rw [integral_const_mul,integral_sub_left_eq_self (fun x => (1+(t*x)^2)⁻¹) volume 4,
      integral_univ_inv_one_add_mul_sq,abs_of_pos ht,mul_div_cancel₀ _ ht.ne']
  have hh (U : ℝ) : (density ρ U)^2 ≤ H U := by
    have ht₁ : density ρ U = ρ⁻¹/(1+t*|4-U|) := by
      unfold density scale t
      field_simp
      ring
    rw [ht₁,div_pow,inv_pow]
    change t / _ ≤ t * (1 + (t*(4-U))^2)⁻¹
    rw [← div_eq_mul_inv]
    refine div_le_div_of_nonneg_left ht.le (by positivity) ?_
    rw [add_sq,mul_pow,mul_pow t |4-U|,sq_abs]
    linarith only [mul_nonneg ht.le (abs_nonneg (4-U))]
  have hc : Continuous (density ρ) := by
    exact continuous_const.div (show Continuous (scale ρ) by unfold scale; fun_prop)
      (fun U => (scale_pos hr U).ne')
  have hj : Integrable (fun U => (density ρ U)^2) :=
    hi.mono' (hc.pow 2).aestronglyMeasurable (ae_of_all _ fun U => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hh U)
  exact ⟨hj,(integral_mono hj hi hh).trans_eq he⟩

#print axioms density_sq

end Defect
end Flandrin.OpposingTemporal.Stationary.Low
