module
public import ShearClock
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
@[expose] public section

/-! Supplement Section 4.2. Evaluation of the two real Gaussian integrals
without squaring a branch choice inside a complex integral. -/

noncomputable section
namespace Flandrin.ShearVacuum
open MeasureTheory Complex
variable {a c : ℂ}

def gaussianPair (a c : ℂ) (t : ℝ) (y : ℝ × ℝ) : ℂ :=
  exp (-a * (y.1:ℂ)^2 - c * (y.2:ℂ)^2 - I*t*y.1*y.2)

theorem gaussianPair_norm (a c : ℂ) (t : ℝ) (y : ℝ × ℝ) :
    ‖gaussianPair a c t y‖ =
      Real.exp (-a.re * y.1^2) * Real.exp (-c.re * y.2^2) := by
  rw [gaussianPair,norm_exp,← Real.exp_add]
  congr 1
  simp only [← ofReal_pow,sub_re,mul_re,ofReal_re,ofReal_im,neg_re,
    I_re,I_im,mul_im]
  ring

theorem gaussianPair_L1 (ha : 0 < a.re) (hc : 0 < c.re) (t : ℝ) :
    Integrable (gaussianPair a c t) (volume.prod volume) := by
  apply (integrable_exp_neg_mul_sq ha).mul_prod (integrable_exp_neg_mul_sq hc) |>.mono'
  · exact (by unfold gaussianPair; fun_prop : Continuous (gaussianPair a c t)).aestronglyMeasurable
  · exact ae_of_all _ (fun y => (gaussianPair_norm _ _ _ _).le)

def gaussRoot (a : ℂ) := (Real.pi / a : ℂ) ^ (1/2 : ℂ)
def pivot (a c : ℂ) (t : ℝ) : ℂ := a + (t:ℂ)^2/(4*c)

theorem pivot_pos (ha : 0 < a.re) (hc : 0 < c.re) (t : ℝ) :
    0 < (pivot a c t).re := by
  have hi : 0 ≤ (4*c).re := by simp [mul_re]; positivity
  rw [pivot,add_re,← ofReal_pow,div_re,ofReal_im,ofReal_re]
  exact add_pos_of_pos_of_nonneg ha (by rw [zero_mul,zero_div,add_zero]; exact div_nonneg (mul_nonneg (sq_nonneg _) hi) (normSq_nonneg _))

theorem gaussianPair_integral (ha : 0 < a.re) (hc : 0 < c.re) (t : ℝ) :
    (∫ y, gaussianPair a c t y ∂volume.prod volume) =
      gaussRoot (pivot a c t) * gaussRoot c := by
  rw [integral_prod _ (gaussianPair_L1 ha hc t)]
  unfold gaussRoot
  rw [← integral_gaussian_complex (pivot_pos ha hc t),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with x
  have he (y : ℝ) : gaussianPair a c t (x,y) =
      exp (-c * (y:ℂ)^2 + (-I*t*x)*y + -a*(x:ℂ)^2) := by
    unfold gaussianPair
    congr 1
    ring
  simp_rw [he]
  rw [integral_cexp_quadratic (show (-c).re < 0 by simpa using hc),neg_neg,mul_comm]
  congr 2
  unfold pivot
  rw [mul_pow,mul_pow,neg_sq,I_sq]
  ring

#print axioms gaussianPair_integral
end Flandrin.ShearVacuum
