module
public import RidgeOperator
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! Gaussian comparison for exterior trimming in the oval criterion §4. -/
noncomputable section
namespace Wigner.Oval
open MeasureTheory Real

def heat (h t : ℝ) := (√(π*h))⁻¹ * exp (-h⁻¹ * t^2)

def blur (h : ℝ) (j : ℝ → ℝ) (s : ℝ) := ∫ t, heat h t * j (s-t)

theorem heat_pos {h : ℝ} (hh : 0 < h) (t : ℝ) : 0 < heat h t := by
  unfold heat
  positivity

theorem heat_integrable {h : ℝ} (hh : 0 < h) : Integrable (heat h) :=
  (integrable_exp_neg_mul_sq (inv_pos.mpr hh)).const_mul _

theorem heat_mass {h : ℝ} (hh : 0 < h) : ∫ t, heat h t = 1 := by
  unfold heat
  rw [integral_const_mul, integral_gaussian, div_inv_eq_mul, inv_mul_cancel₀]
  positivity

theorem heat_far {h d t : ℝ} (hh : 0 < h) (hd : 0 < d) (ht : d ≤ |t|) :
    heat h t ≤ (√2 * exp (-(d^2/2)/h)) * heat (2*h) t := by
  have hsq : d^2 ≤ t^2 := by simpa using pow_le_pow_left₀ hd.le ht 2
  have hle : -h⁻¹*t^2 ≤ -(d^2/2)/h + -(2*h)⁻¹*t^2 := by
    field_simp
    linarith
  unfold heat
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hle) (by positivity : 0 ≤ (√(π*h))⁻¹)).trans_eq ?_
  rw [exp_add, show π*(2*h) = 2*(π*h) by ring, sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h2 : √2 ≠ (0:ℝ) := by positivity
  field_simp

theorem blur_measurable {j : ℝ → ℝ} (hj : Measurable j) (h : ℝ) :
    Measurable (blur h j) := by
  have hm : Measurable (fun p : ℝ × ℝ => heat h p.2 * j (p.1-p.2)) := by
    unfold heat
    fun_prop
  exact StronglyMeasurable.integral_prod_right
    (f := fun s t => heat h t * j (s-t)) hm.stronglyMeasurable |>.measurable

theorem blur_integrable {j : ℝ → ℝ} {M h : ℝ} (hh : 0 < h) (hj : Measurable j)
    (hb : ∀ x, |j x| ≤ M) (s : ℝ) : Integrable (fun t => heat h t * j (s-t)) := by
  refine ((heat_integrable hh).mul_const M).mono' ?_ ?_
  · exact ((heat_integrable hh).aestronglyMeasurable.mul
      (hj.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heat_pos hh t)]
  exact mul_le_mul_of_nonneg_left (hb _) (heat_pos hh t).le

theorem blur_le {j : ℝ → ℝ} {M h d a s : ℝ} (hh : 0 < h) (hd : 0 < d)
    (hj : Measurable j) (hb : ∀ x, |j x| ≤ M) (ha : 0 ≤ a)
    (hl : ∀ t, |t| < d → j (s-t) ≤ a) :
    blur h j s ≤ a + M * √2 * exp (-(d^2/2)/h) := by
  have hh' : 0 < 2*h := by positivity
  have hm := (abs_nonneg _).trans (hb 0)
  let e := M * √2 * exp (-(d^2/2)/h)
  have he : 0 ≤ e := by unfold e; positivity
  have hi := (heat_integrable hh).const_mul a
  have hi' := (heat_integrable hh').const_mul e
  calc
    _ ≤ ∫ t, a * heat h t + e * heat (2*h) t := by
      refine integral_mono (blur_integrable hh hj hb s) (hi.add hi') ?_
      intro t
      change heat h t * j (s-t) ≤ a * heat h t + e * heat (2*h) t
      rcases lt_or_ge |t| d with ht | ht
      · rw [mul_comm (heat h t)]
        exact le_add_of_le_of_nonneg
          (mul_le_mul_of_nonneg_right (hl t ht) (heat_pos hh t).le)
          (mul_nonneg he (heat_pos hh' t).le)
      · refine le_add_of_nonneg_of_le (mul_nonneg ha (heat_pos hh t).le) ?_
        exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb _)) (heat_pos hh t).le).trans
          ((mul_le_mul_of_nonneg_right (heat_far hh hd ht) hm).trans_eq (by unfold e; ring))
    _ = _ := by rw [integral_add hi hi', integral_const_mul, integral_const_mul,
                     heat_mass hh, heat_mass hh', mul_one, mul_one]

#print axioms blur_le
end Wigner.Oval
