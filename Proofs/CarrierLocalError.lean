module
public import CarrierGaussianDisk

@[expose] public section

/-! Local comparison for the normalized one-sided Gaussian transform
on the real line. Outside the interval of agreement half the Gaussian
supplies the exponential loss. The estimate is uniform in the center. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real MeasureTheory Set Filter Topology

theorem gaussianH_local_error {h g : ℝ → ℂ} {A B D L x : ℝ}
    (hL : 0 < L) (hx : |x| ≤ 2) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hh : AEStronglyMeasurable h volume) (hg : AEStronglyMeasurable g volume)
    (hbound : ∀ y, ‖h y‖ ≤ D) (gbound : ∀ y, ‖g y‖ ≤ D)
    (hnear : ∀ y : ℝ, |y| ≤ 3 → ‖h y - g y‖ ≤ A)
    (hfar : ∀ y : ℝ, 3 < |y| → ‖h y - g y‖ ≤ B) :
    ‖gaussianH h L x - gaussianH g L x‖ ≤ √2 * (A+B*exp (-(L/2))) := by
  have hl := half_pos hL
  let C := A+B*exp (-(L/2))
  have hmi : Integrable (fun y : ℝ => C * exp (-(L/2)*(y-x)^2)) :=
    ((integrable_exp_neg_mul_sq hl).comp_sub_right x).const_mul _
  let F (y : ℝ) := gaussianFactor L (x:ℂ) y * h y
  let G (y : ℝ) := gaussianFactor L (x:ℂ) y * g y
  have hi : Integrable F := gaussian_bounded_integrable hL hh hbound _
  have hj : Integrable G := gaussian_bounded_integrable hL hg gbound _
  have hpt (y : ℝ) : ‖F y - G y‖ ≤ C * exp (-(L/2)*(y-x)^2) := by
    unfold F G
    rw [← mul_sub, norm_mul, norm_gaussianFactor]
    simp only [Complex.ofReal_im, Complex.ofReal_re, zero_pow (by norm_num : 2 ≠ 0),
      mul_zero,add_zero,exp_zero,one_mul]
    rw [show -L*(y-x)^2 = -(L/2)*(y-x)^2 + -(L/2)*(y-x)^2 by ring,
      exp_add,mul_assoc,mul_comm C]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    rcases le_or_gt |y| 3 with hy|hy
    · exact (mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl.le) (sq_nonneg _)))).trans
        ((hnear y hy).trans (le_add_of_nonneg_right (mul_nonneg hb (exp_pos _).le)))
    · have hs : 1 ≤ (y-x)^2 := by
        rw [← sq_abs]
        have h1 : 1 ≤ |y-x| := by linarith [abs_sub_abs_le_abs_sub y x]
        nlinarith
      have he : exp (-(L/2)*(y-x)^2) ≤ exp (-(L/2)) := exp_le_exp.mpr (by nlinarith)
      exact (mul_le_mul he (hfar y hy) (norm_nonneg _) (exp_pos _).le).trans
        (by rw [mul_comm]; exact le_add_of_nonneg_left ha)
  have hn := (norm_integral_le_integral_norm (F-G)).trans
    (integral_mono (hi.sub hj).norm hmi hpt)
  have hsq : √(L/π) * √(π/(L/2)) = √2 := by
    rw [← sqrt_mul (by positivity),show L/π*(π/(L/2)) = 2 by field_simp]
  change ‖((√(L/π):ℝ):ℂ) * (∫ y, F y) - ((√(L/π):ℝ):ℂ) * (∫ y, G y)‖ ≤ _
  rw [← mul_sub, ← integral_sub hi hj,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hn (sqrt_nonneg _)).trans_eq ?_
  rw [integral_const_mul,integral_sub_right_eq_self (fun y : ℝ => exp (-(L/2)*y^2)) x,
    integral_gaussian, mul_left_comm, ← hsq]
  unfold C
  ring

#print axioms gaussianH_local_error
end Wigner.NegativeCorrection
