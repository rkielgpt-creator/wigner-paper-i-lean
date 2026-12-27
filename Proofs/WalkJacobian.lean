module
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The two correlation coordinates

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at d453a6b7, for the estimate in walk.tex 52-56.
Translation and one-dimensional scaling account for the determinant of
the map `(q,y) ↦ (q+y,q-y)`.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory

private theorem integral_double_sub {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (G : ℝ → E) (x : ℝ) :
    (∫ q : ℝ, G (2*q - x)) = (2:ℝ)⁻¹ • ∫ t, G t := by
  rw [Measure.integral_comp_mul_left (fun t => G (t - x)) 2,
    abs_of_pos (by norm_num : 0 < (2 : ℝ)⁻¹), integral_sub_right_eq_self]

/-- First translate `y` to `x = q + y`. After Fubini the remaining coordinate
`2q - x` contributes the inverse Jacobian `1/2`. -/
theorem correlation_integral {F G : ℝ → ℂ} (hf : Continuous F) (hg : Continuous G)
    (hF : Integrable F) (hG : Integrable G) :
    (∫ q : ℝ, ∫ y : ℝ, F (q+y) * G (q-y)) = (2:ℂ)⁻¹ * (∫ x, F x) * ∫ x, G x := by
  have htrans (q : ℝ) : (∫ y : ℝ, F (q+y) * G (q-y)) =
      ∫ x : ℝ, F x * G (2*q-x) := by
    rw [← integral_add_left_eq_self (fun x => F x * G (2*q-x)) q]
    simp_rw [show ∀ y : ℝ, 2*q-(q+y) = q-y from fun y => by ring]
  have hi : Integrable (Function.uncurry fun q x : ℝ => F x * G (2*q-x))
      (volume.prod volume) := by
    have hc : Continuous (Function.uncurry fun q x : ℝ => F x * G (2*q-x)) :=
      (hf.comp continuous_snd).mul
        (hg.comp ((continuous_const.mul continuous_fst).sub continuous_snd))
    refine (integrable_prod_iff' hc.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · filter_upwards with x
      have ht := (measurePreserving_sub_right volume x).integrable_comp_of_integrable hG
      exact (ht.comp_mul_left' (by norm_num : (2:ℝ) ≠ 0)).const_mul (F x)
    · simp only [Function.uncurry_apply_pair, norm_mul, integral_const_mul]
      simp_rw [integral_double_sub (fun t => ‖G t‖)]
      exact hF.norm.mul_const _
  simp_rw [htrans]
  rw [integral_integral_swap hi]
  simp_rw [integral_const_mul, integral_double_sub G]
  rw [integral_mul_const, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  ring

#print axioms correlation_integral
end Wigner.Walk
