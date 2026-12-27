module
public import ShearKernelReal

@[expose] public section

/-! Determinant identities for the kernel of the adjoint composed with
the original operator. The smaller and larger eigenvalues of the real
quadratic form are positive even at the caustic. -/

noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real ComplexConjugate

def center (α : ℝ) (B C : ℂ) : ℂ := B - C^2 / ↑(8*α)
def coupling (α : ℝ) (C : ℂ) : ℝ := normSq C / (4*α)
def a (b : ℝ) (s : ℂ) (t : ℝ) : ℝ :=
  (center (A b s t).re (B b s t) (C b s t)).re
def E (b : ℝ) (s : ℂ) (t : ℝ) : ℝ := coupling (A b s t).re (C b s t)
def κ (b : ℝ) (s : ℂ) (t : ℝ) : ℝ := √(a b s t ^ 2 - E b s t ^ 2/4)

variable {b : ℝ} {s : ℂ}

theorem center_minus (α : ℝ) (B C : ℂ) :
    (center α B C).re - coupling α C / 2 = B.re - C.re^2 / (4*α) := by
  rw [center,sub_re,div_ofReal_re,sq,mul_re,coupling,normSq_apply]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem center_plus (α : ℝ) (B C : ℂ) :
    (center α B C).re + coupling α C / 2 = B.re + C.im^2 / (4*α) := by
  rw [center,sub_re,div_ofReal_re,sq,mul_re,coupling,normSq_apply]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

theorem det_minus (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    a b s t - E b s t / 2 = s.re^2 / (4*(A b s t).re*b*normSq s) := by
  have hA := A_pos hb hs t
  have hn := normSq_pos.mpr (s_ne_zero hs)
  rw [a,E,center_minus]
  field_simp
  rw [A_re,B_re,C_re,u,v]
  field_simp
  ring

theorem det_plus (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    a b s t + E b s t / 2 = D b s t ^ 2 / (16*(A b s t).re*b^2*normSq s) := by
  have hA := A_pos hb hs t
  have hn := normSq_pos.mpr (s_ne_zero hs)
  rw [a,E,center_plus]
  field_simp
  rw [A_re,B_re,C_im,u,v,D_sq hb]
  field_simp
  rw [normSq_apply]
  ring

theorem a_pos (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) : 0 < a b s t := by
  have hA := A_pos hb hs t
  have hn := normSq_pos.mpr (s_ne_zero hs)
  have hm : 0 < a b s t - E b s t / 2 := by rw [det_minus hb hs]; positivity
  have hp : 0 < a b s t + E b s t / 2 := by
    have hD := D_pos hb hs t
    rw [det_plus hb hs]
    positivity
  linarith only [hm,hp]

theorem κ_sq (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    κ b s t ^ 2 = a b s t ^ 2 - E b s t ^ 2/4 := by
  unfold κ
  apply Real.sq_sqrt
  rw [show a b s t ^ 2 - E b s t ^ 2/4 =
    (a b s t - E b s t/2) * (a b s t + E b s t/2) by ring,det_minus hb hs,det_plus hb hs]
  have hA := A_pos hb hs t
  have hn := normSq_pos.mpr (s_ne_zero hs)
  positivity

theorem κ_eq (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    κ b s t = √b*s.re*D b s t / (8*(A b s t).re*b^2*normSq s) := by
  have hA := A_pos hb hs t
  have hn := normSq_pos.mpr (s_ne_zero hs)
  have hD := D_pos hb hs t
  apply (sq_eq_sq₀ (by unfold κ; positivity) (by positivity)).mp
  rw [κ_sq hb hs,show a b s t ^ 2 - E b s t ^ 2/4 =
    (a b s t - E b s t/2) * (a b s t + E b s t/2) by ring,
    det_minus hb hs,det_plus hb hs,div_pow,mul_pow,mul_pow,Real.sq_sqrt hb.le]
  field_simp
  ring

theorem κ_pos (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) : 0 < κ b s t := by
  have hA := A_pos hb hs t
  have hn := normSq_pos.mpr (s_ne_zero hs)
  have hD := D_pos hb hs t
  rw [κ_eq hb hs]
  positivity

theorem a_add_κ (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    a b s t + κ b s t = (D b s t + 2 * √b * s.re)^2 / (32*(A b s t).re*b^2*normSq s) := by
  have hA := A_pos hb hs t
  have hn := normSq_pos.mpr (s_ne_zero hs)
  rw [show a b s t = ((a b s t - E b s t/2) + (a b s t + E b s t/2))/2 by ring,
    det_minus hb hs,det_plus hb hs,κ_eq hb hs,add_sq,mul_pow,mul_pow,Real.sq_sqrt hb.le]
  field_simp
  ring

theorem kernel_eigenvalue (hb : 0 < b) (hs : 0 < s.re) (t : ℝ) :
    ‖prefactor b s‖^2 * √(π/(2*(A b s t).re)) * √(π/(a b s t + κ b s t)) =
      (D b s t + 2*√b*s.re)⁻¹ := by
  have hA := A_pos hb hs t
  have hn := normSq_pos.mpr (s_ne_zero hs)
  have hD := D_pos hb hs t
  have ha := a_pos hb hs t
  have hk := κ_pos hb hs t
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [prefactor_norm_sq hb hs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),div_pow,mul_pow,Complex.sq_norm,a_add_κ hb hs,inv_pow]
  field_simp
  ring

#print axioms det_minus
#print axioms det_plus
#print axioms kernel_eigenvalue
end Flandrin.Shear
