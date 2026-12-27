module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The scalar Weyl kernel for opposing shears. Its prefactor uses the
principal half-power in the Fourier integral of a complex Gaussian. -/

noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real ComplexConjugate

def D (b : ℝ) (s : ℂ) (t : ℝ) : ℝ :=
  √((1-t^2/4+b*normSq s)^2 + b*s.re^2*t^2)

def prefactor (b : ℝ) (s : ℂ) : ℂ := (π / (b*s)) ^ (1/2:ℂ) / (2*π)

def kernel (b : ℝ) (s : ℂ) (t x y : ℝ) : ℂ :=
  prefactor b s * exp (-s * ((x:ℂ) + y)^2 / 4 -
    ((1 - (t:ℂ)/2)*x - (1 + (t:ℂ)/2)*y)^2 / (4 * b * s))

def u (t : ℝ) := 1 - t/2
def v (t : ℝ) := 1 + t/2
def P (b : ℝ) (s : ℂ) : ℂ := s⁻¹ * (b:ℂ)⁻¹
def A (b : ℝ) (s : ℂ) (t : ℝ) : ℂ := (s + P b s * ↑(u t ^ 2)) / 4
def B (b : ℝ) (s : ℂ) (t : ℝ) : ℂ := (s + P b s * ↑(v t ^ 2)) / 4
def C (b : ℝ) (s : ℂ) (t : ℝ) : ℂ := (P b s * ↑(u t * v t) - s) / 2

theorem kernel_exp (b : ℝ) (s : ℂ) (t x y : ℝ) :
    kernel b s t x y = prefactor b s *
      exp (-A b s t * x^2 - B b s t * y^2 + C b s t * x * y) := by
  unfold kernel A B C P u v
  push_cast
  congr 2
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem kernel_continuous (b : ℝ) (s : ℂ) (t : ℝ) :
    Continuous (Function.uncurry (kernel b s t)) := by
  unfold Function.uncurry
  simp_rw [kernel_exp]
  fun_prop

theorem s_ne_zero {s : ℂ} (hs : 0 < s.re) : s ≠ 0 :=
  fun h => (by simp [h] at hs)

theorem D_sq {b : ℝ} (hb : 0 < b) (s : ℂ) (t : ℝ) :
    D b s t ^ 2 = (1-t^2/4+b*normSq s)^2 + b*s.re^2*t^2 := by
  unfold D
  exact Real.sq_sqrt (by positivity)

theorem D_pos {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    0 < D b s t := by
  unfold D
  by_cases ht : t = 0
  · simp only [ht,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_div,
      sub_zero,mul_zero,add_zero]
    have h := normSq_nonneg s
    positivity
  · positivity

theorem prefactor_norm_sq {b : ℝ} {s : ℂ} (hb : 0 < b) (hs : 0 < s.re) :
    ‖prefactor b s‖^2 = 1 / (4*π*b*‖s‖) := by
  have hn := norm_pos_iff.mpr (s_ne_zero hs)
  rw [prefactor,norm_div,div_pow,show (1/2:ℂ) = ↑(1/2:ℝ) by norm_num,
    norm_cpow_real,← Real.sqrt_eq_rpow,Real.sq_sqrt (norm_nonneg _),
    norm_div,norm_mul,norm_mul]
  norm_num [Real.norm_eq_abs,abs_of_pos hb,abs_of_pos Real.pi_pos]
  field_simp
  ring

#print axioms kernel_exp
#print axioms prefactor_norm_sq
end Flandrin.Shear
