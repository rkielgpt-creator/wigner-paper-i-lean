module
public import ShearKernelDeterminant

@[expose] public section

/-! The adjoint composition is a real Gaussian conjugated by an explicit
unitary multiplier. Keeping this phase gives the sharp lower bound. -/

noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real ComplexConjugate

def phase (r : ℝ) (y : ℝ) : ℂ := exp (↑(r*y^2) * I)

theorem phase_norm (r y : ℝ) : ‖phase r y‖ = 1 := by
  rw [phase,norm_exp,mul_re,ofReal_im,I_re,mul_zero,zero_mul,sub_zero,Real.exp_zero]

theorem phase_continuous (r : ℝ) : Continuous (phase r) := by
  unfold phase
  fun_prop

theorem sqrt_cpow {r : ℝ} (hr : 0 ≤ r) : (r:ℂ)^(1/2:ℂ) = ↑(√r) := by
  rw [Real.sqrt_eq_rpow,ofReal_cpow hr]
  norm_num

private theorem gram_product (c A B C : ℂ) (x y z : ℝ) :
    conj (c * exp (-A * x^2 - B * y^2 + C*x*y)) *
      (c * exp (-A * x^2 - B * z^2 + C*x*z)) =
    ↑(‖c‖^2) * exp (-↑(2*A.re) * x^2 + (conj C*y+C*z)*x +
      (-conj B*y^2 - B*z^2)) := by
  rw [map_mul,← exp_conj,Complex.sq_norm,← mul_conj,← add_conj]
  rw [show ∀ a b : ℂ, conj c * exp a * (c * exp b) = c * conj c * exp (a+b)
    from fun a b => by rw [exp_add]; ring]
  congr 2
  simp only [map_add,map_sub,map_neg,map_mul,map_pow,conj_ofReal]
  ring

private theorem gram_center {α : ℝ} (hα : 0 < α) (B C : ℂ) (y z : ℝ) :
    -conj B*y^2 - B*z^2 - (conj C*y+C*z)^2/(4 * -↑(2*α)) =
    -conj (center α B C)*y^2 - center α B C*z^2 + ↑(coupling α C)*y*z := by
  rw [center,coupling,ofReal_div,← mul_conj,map_sub,map_div₀,map_pow,conj_ofReal]
  push_cast
  have h : (α : ℂ) ≠ 0 := ofReal_ne_zero.mpr hα.ne'
  field_simp
  ring

private theorem gram_phase (w : ℂ) (e y z : ℝ) :
    exp (-conj w*y^2 - w*z^2 + (e:ℂ)*y*z) =
      phase w.im y * conj (phase w.im z) *
        ↑(Real.exp (-w.re * (y^2+z^2) + e*y*z)) := by
  rw [phase,phase,← exp_conj,ofReal_exp,← exp_add,← exp_add]
  congr 1
  have hw : conj w = ↑w.re - ↑w.im * I := by
    apply Complex.ext <;> simp
  rw [hw,show w * (z:ℂ)^2 = (↑w.re + ↑w.im * I) * z^2 by rw [re_add_im]]
  simp only [map_mul,conj_ofReal,conj_I]
  push_cast
  ring

theorem gaussian_gram (c A B C : ℂ) (hA : 0 < A.re) (y z : ℝ) :
    (∫ x : ℝ, conj (c * exp (-A * x^2 - B * y^2 + C*x*y)) *
      (c * exp (-A * x^2 - B * z^2 + C*x*z))) =
    phase (center A.re B C).im y * conj (phase (center A.re B C).im z) *
      ↑(‖c‖^2 * √(π/(2*A.re)) * Real.exp
        (-(center A.re B C).re * (y^2+z^2) + coupling A.re C*y*z)) := by
  simp_rw [gram_product]
  have h : (-↑(2*A.re):ℂ).re < 0 := by rw [neg_re,ofReal_re]; linarith
  rw [integral_const_mul,integral_cexp_quadratic h,neg_neg,← ofReal_div,
    sqrt_cpow (by positivity),gram_center hA,gram_phase,ofReal_mul,ofReal_mul]
  ring

variable {b : ℝ} {s : ℂ}

theorem kernel_gram (hb : 0 < b) (hs : 0 < s.re) (t y z : ℝ) :
    (∫ x, conj (kernel b s t x y) * kernel b s t x z) =
    phase (center (A b s t).re (B b s t) (C b s t)).im y *
      conj (phase (center (A b s t).re (B b s t) (C b s t)).im z) *
      ↑(‖prefactor b s‖^2 * √(π/(2*(A b s t).re)) * Real.exp
        (-a b s t * (y^2+z^2) + E b s t*y*z)) := by
  simp_rw [kernel_exp]
  exact gaussian_gram _ _ _ _ (A_pos hb hs t) y z

theorem kernel_gram_norm (hb : 0 < b) (hs : 0 < s.re) (t y z : ℝ) :
    ‖∫ x, conj (kernel b s t x y) * kernel b s t x z‖ =
      ‖prefactor b s‖^2 * √(π/(2*(A b s t).re)) * Real.exp
        (-a b s t * (y^2+z^2) + E b s t*y*z) := by
  rw [kernel_gram hb hs,norm_mul,norm_mul,phase_norm,norm_conj,phase_norm,one_mul,
    one_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]

theorem kernel_phase (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    ∃ f : ℝ → ℂ, Continuous f ∧ (∀ y, ‖f y‖ = 1) ∧ ∀ y z,
      (∫ x, conj (kernel b s t x y) * kernel b s t x z) =
        f y * conj (f z) * (‖∫ x, conj (kernel b s t x y) * kernel b s t x z‖ : ℂ) := by
  refine ⟨phase (center (A b s t).re (B b s t) (C b s t)).im,
    phase_continuous _, phase_norm _,fun y z => ?_⟩
  rw [kernel_gram_norm hb hs,kernel_gram hb hs]

#print axioms gaussian_gram
#print axioms kernel_gram_norm
#print axioms kernel_phase
end Flandrin.Shear
