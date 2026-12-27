module
public import ShearKernel

@[expose] public section

/-! Real and imaginary parts of the one-coordinate Gaussian. The real
part controls both independent directions in the kernel. -/

noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real ComplexConjugate

variable {b : ℝ} {s : ℂ}

theorem P_re (b : ℝ) (s : ℂ) : (P b s).re = s.re / (b * normSq s) := by
  rw [P,← ofReal_inv,mul_re,inv_re,ofReal_re,ofReal_im,mul_zero,sub_zero]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

theorem P_im (b : ℝ) (s : ℂ) : (P b s).im = -s.im / (b * normSq s) := by
  rw [P,← ofReal_inv,mul_im,inv_im,ofReal_im,ofReal_re,mul_zero,zero_add]
  simp only [div_eq_mul_inv,mul_inv_rev,mul_assoc]

theorem A_re (b : ℝ) (s : ℂ) (t : ℝ) :
    (A b s t).re = (s.re + s.re / (b*normSq s) * u t ^ 2) / 4 := by
  simp [A,P_re,-ofReal_pow]

theorem B_re (b : ℝ) (s : ℂ) (t : ℝ) :
    (B b s t).re = (s.re + s.re / (b*normSq s) * v t ^ 2) / 4 := by
  simp [B,P_re,-ofReal_pow]

theorem C_re (b : ℝ) (s : ℂ) (t : ℝ) :
    (C b s t).re = (s.re / (b*normSq s) * (u t * v t) - s.re) / 2 := by
  simp [C,P_re]

theorem C_im (b : ℝ) (s : ℂ) (t : ℝ) :
    (C b s t).im = (-s.im / (b*normSq s) * (u t * v t) - s.im) / 2 := by
  simp [C,P_im]

theorem A_pos (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    0 < (A b s t).re := by
  rw [A_re]
  have hn := normSq_pos.mpr (s_ne_zero hs)
  positivity

theorem kernel_norm (b : ℝ) (s : ℂ) (t x y : ℝ) :
    ‖kernel b s t x y‖ = ‖prefactor b s‖ * Real.exp
      (-(s.re/4) * (x + y)^2 - s.re/(b*normSq s)/4 * (u t*x - v t*y)^2) := by
  rw [kernel_exp,norm_mul,norm_exp]
  congr 2
  simp only [← ofReal_pow,mul_re,mul_im,ofReal_re,ofReal_im,neg_re,sub_re,add_re,
    mul_zero,sub_zero,A_re,B_re,C_re]
  ring

private theorem two_squares (t x y : ℝ) :
    x^2+y^2 ≤ (1 + t^2)*(x+y)^2 + (u t*x - v t*y)^2 := by
  unfold u v
  nlinarith only [sq_nonneg ((x-y) - t*(x+y)),sq_nonneg (t*(x+y)),sq_nonneg (x+y)]

theorem kernel_bound (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    ∃ c δ : ℝ, 0 ≤ c ∧ 0 < δ ∧ ∀ x y, ‖kernel b s t x y‖ ≤
      c * Real.exp (-δ * (x^2 + y^2)) := by
  have hn := normSq_pos.mpr (s_ne_zero hs)
  let δ := min (s.re/4 / (1+t^2)) (s.re/(b*normSq s)/4)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨‖prefactor b s‖,δ,norm_nonneg _,hd,fun x y => ?_⟩
  rw [kernel_norm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [Real.exp_le_exp]
  have ha : δ * (1+t^2) ≤ s.re/4 := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hb' : δ ≤ s.re/(b*normSq s)/4 := min_le_right _ _
  nlinarith only [mul_le_mul_of_nonneg_left (two_squares t x y) hd.le,
    mul_le_mul_of_nonneg_right ha (sq_nonneg (x+y)),
    mul_le_mul_of_nonneg_right hb' (sq_nonneg (u t*x - v t*y))]

#print axioms kernel_bound
end Flandrin.Shear
