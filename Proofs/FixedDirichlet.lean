module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section
/-! Dirichlet's integral with a uniform tail estimate. -/
noncomputable section
namespace Flandrin.FixedCount.Dirichlet
open MeasureTheory Real Set Filter Topology

def integrand (x y : ℝ) := exp (-x*y) * sin x
def integral (R : ℝ) := ∫ x in (0:ℝ)..R, sinc x

theorem laplace {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioi (0:ℝ), integrand x y) = sinc x := by
  unfold integrand
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hx),sinc_of_ne_zero hx.ne']
  simp
  ring

theorem abs_laplace {x : ℝ} (hx : 0 < x) :
    (∫ y in Ioi (0:ℝ), ‖integrand x y‖) = |sinc x| := by
  unfold integrand
  simp_rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hx),sinc_of_ne_zero hx.ne',
    abs_div,abs_of_pos hx,Real.norm_eq_abs]
  simp
  ring

theorem swap (R : ℝ) (hR : 0 ≤ R) :
    integral R = ∫ y in Ioi (0:ℝ), ∫ x in (0:ℝ)..R, integrand x y := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 R)
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hc : Continuous (Function.uncurry integrand) := by
    unfold Function.uncurry integrand
    fun_prop
  have hi : Integrable (Function.uncurry integrand) (μ.prod ν) := by
    apply (integrable_prod_iff hc.aestronglyMeasurable).mpr
    constructor
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx.1) 0).mul_const (sin x)
    · have hs : Integrable (fun x => |sinc x|) μ :=
        continuous_sinc.abs.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      refine hs.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact (abs_laplace hx.1).symm
  unfold integral
  simp_rw [intervalIntegral.integral_of_le hR]
  exact (integral_congr_ae (μ := μ) (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (laplace hx.1).symm)).trans (integral_integral_swap hi)

def residual (R y : ℝ) := exp (-R*y) * (cos R + y*sin R)/(1+y^2)

theorem eval (R y : ℝ) :
    (∫ x in (0:ℝ)..R, integrand x y) = (1+y^2)⁻¹ - residual R y := by
  have hd (x : ℝ) : HasDerivAt (fun t => -residual t y) (integrand x y) x := by
    have h := (((((hasDerivAt_id' x).neg.mul_const y).exp).mul
      ((hasDerivAt_cos x).add ((hasDerivAt_sin x).const_mul y))).div_const (1+y^2)).neg
    unfold residual integrand
    convert h using 1
    simp only [Pi.neg_apply,Pi.add_apply]
    field_simp
    ring
  have hc : Continuous (fun x => integrand x y) := by unfold integrand; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  simp [residual]
  ring

theorem residual_le (R y : ℝ) : ‖residual R y‖ ≤ exp (-R*y) * 2 := by
  unfold residual
  rw [Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (exp_pos _),abs_of_pos (by positivity : 0 < 1+y^2)]
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  rw [div_le_iff₀ (by positivity : 0 < 1+y^2)]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have h := mul_le_of_le_one_right (abs_nonneg y) (abs_sin_le_one R)
  nlinarith [abs_cos_le_one R,sq_nonneg (|y|-1),sq_abs y]

theorem dirichlet_error {R : ℝ} (hR : 0 < R) :
    |integral R - π/2| ≤ 2/R := by
  have h := (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hR) 0).mul_const 2
  have hi : IntegrableOn (residual R) (Ioi (0:ℝ)) := by
    apply h.mono' _ (ae_of_all _ fun y => residual_le R y)
    exact (show Continuous (residual R) by unfold residual; fun_prop (disch := intro u; positivity)).aestronglyMeasurable
  rw [swap R hR.le]
  simp_rw [eval]
  rw [integral_sub integrable_inv_one_add_sq.integrableOn hi,integral_Ioi_inv_one_add_sq,
    arctan_zero,sub_zero,sub_right_comm,sub_self,zero_sub,abs_neg,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le h (ae_of_all _ fun y => residual_le R y)).trans_eq ?_
  rw [integral_mul_const,integral_exp_mul_Ioi (neg_lt_zero.mpr hR)]
  simp
  ring

#print axioms dirichlet_error
end Flandrin.FixedCount.Dirichlet
