module
public import ShearKernelComposition
public import ShearSchurData
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! A positive square-integrable eigenfunction for the absolute value
of the adjoint kernel. This supplies both parts of the sharp Schur test. -/

noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real ComplexConjugate

def weight (k y : ℝ) : ℝ := Real.exp (-k*y^2)

theorem weight_continuous (k : ℝ) : Continuous (weight k) := by
  unfold weight
  fun_prop

theorem weight_pos (k y : ℝ) : 0 < weight k y := Real.exp_pos _

theorem weight_memLp {k : ℝ} (hk : 0 < k) : MemLp (weight k) 2 volume := by
  rw [memLp_two_iff_integrable_sq (weight_continuous k).aestronglyMeasurable]
  have hw (x : ℝ) : weight k x ^ 2 = Real.exp (-(2*k)*x^2) := by
    rw [weight,sq,← Real.exp_add]
    congr 1
    ring
  simp_rw [hw]
  exact integrable_exp_neg_mul_sq (by positivity)

private theorem weight_square {a e k : ℝ} (h : 0 < a+k)
    (hk : k^2 = a^2 - e^2/4) (y z : ℝ) :
    -a*(y^2+z^2)+e*y*z + -k*z^2 =
      -(a+k)*(z + -e*y/(2*(a+k)))^2 + -k*y^2 := by
  have he : e^2 = 4*(a^2-k^2) := by linarith only [hk]
  field_simp
  ring_nf
  rw [he]
  ring

theorem gaussian_weight_integral {a e k : ℝ} (h : 0 < a+k)
    (hk : k^2 = a^2 - e^2/4) (c y : ℝ) :
    (∫ z, c * Real.exp (-a*(y^2+z^2)+e*y*z) * weight k z) =
      c * √(π/(a+k)) * weight k y := by
  have hw (z : ℝ) : c * Real.exp (-a*(y^2+z^2)+e*y*z) * weight k z =
      c * Real.exp (-(a+k)*(z + -e*y/(2*(a+k)))^2) * weight k y := by
    rw [weight,weight,mul_assoc,← Real.exp_add,weight_square h hk,Real.exp_add,mul_assoc]
  simp_rw [hw]
  rw [integral_mul_const, integral_const_mul,integral_add_right_eq_self
    (fun z : ℝ => Real.exp (-(a+k)*z^2)),integral_gaussian]

variable {b : ℝ} {s : ℂ}

theorem kernel_weight_integral (hb : 0 < b) (hs : 0 < s.re) (t y : ℝ) :
    (∫ z, ‖∫ x, conj (kernel b s t x y) * kernel b s t x z‖ * weight (κ b s t) z) =
      (D b s t + 2*√b*s.re)⁻¹ * weight (κ b s t) y := by
  simp_rw [kernel_gram_norm hb hs]
  rw [gaussian_weight_integral (add_pos (a_pos hb hs t) (κ_pos hb hs t))
    (κ_sq hb hs t),kernel_eigenvalue hb hs]

theorem kernel_datum (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    ShearSchur.Datum (kernel b s t) ((D b s t + 2 * √b * s.re)⁻¹) := by
  have hD := D_pos hb hs t
  refine ⟨kernel_continuous b s t,kernel_bound hb hs t,by positivity,?_,kernel_phase hb hs t⟩
  refine ⟨weight (κ b s t),weight_continuous _,weight_memLp (κ_pos hb hs t),
    weight_pos _,fun y => ⟨?_,kernel_weight_integral hb hs t y⟩⟩
  by_contra hn
  have hz := kernel_weight_integral hb hs t y
  rw [integral_undef hn] at hz
  exact (mul_pos (by positivity) (weight_pos _ _)).ne hz

#print axioms weight_memLp
#print axioms gaussian_weight_integral
#print axioms kernel_weight_integral
#print axioms kernel_datum
end Flandrin.Shear
