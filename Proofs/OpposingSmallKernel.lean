module
public import OpposingSmallGaussian
public import WignerOpposingTubeLiteralTensorKernelDot
public import OpposingGlobalPhysicalTubeDot
public import OpposingSmallSupport

@[expose] public section

/-! The original Weyl operator in input-first order, and the
uniform low-frequency bound for its scalar Gaussian prefactor. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexInnerProductSpace ComplexConjugate

variable {β M q z : ℝ} {u : ℂ}

theorem weyl_gaussian_columns (hb : 0 < β) (hu : 0 < u.re) (t : ℝ)
    (f g : PhysicalH 4) :
    ⟪g,ShearVacuum.weyl 4 hb hu t f⟫ =
      ∫ y, (∫ x, conj (g x) * gaussianKernel β u t x y) * f y := by
  have hi := (Shear.kernel_datum hb hu t).joint (Lp.memLp f) (Lp.memLp g)
    (Lp.stronglyMeasurable f).measurable (Lp.stronglyMeasurable g).measurable
  rw [ShearVacuum.weyl_kernel,integral_integral_swap hi]
  simp_rw [shearTensor4_gaussianKernel_dot hb hu,integral_mul_const]

/-- The temporal phase is placed in the damped exponential. Its
reciprocal here keeps the weight of the physical operator unchanged. -/
def kernelFactor (β M q z : ℝ) : ℂ :=
  (4*(π:ℂ)*(β:ℂ)*frequency (1/M) (q*z))^(-2:ℤ) * (wave (M*q*z))⁻¹

theorem kernel_scaled (β M q z t : ℝ) (x y : Four) :
    gaussianKernel β (frequency (1/M) (q*z)) t (cartX M x) (cartY M q y) =
      kernelFactor β M q z * damped β M q z t y x := by
  rw [gaussianKernel,kernelFactor,damped,Complex.exp_add,wave,mul_assoc _ (Complex.exp _)⁻¹,
    inv_mul_cancel_left₀ (Complex.exp_ne_zero _)]

theorem kernelFactor_bound (hb : 1 ≤ β) (M : ℝ) (hq : 0 < q) (hz : z ∈ times) :
    ‖kernelFactor β M q z‖ ≤ (q^2)⁻¹ := by
  have hb' := zero_lt_one.trans_le hb
  have hu : q*z ≤ ‖frequency (1/M) (q*z)‖ := by
    refine le_trans ?_ ((le_abs_self _).trans (Complex.abs_im_le_norm _))
    simp [frequency]
  have hqz := mul_pos hq (times_pos hz)
  have hπ : 1 ≤ π := by linarith [Real.two_le_pi]
  have h₄ : (4:ℝ) ≤ 4*π*β := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right (by norm_num) (one_le_mul_of_one_le_of_one_le hπ hb)
  have hlo : q ≤ 4*π*β*‖frequency (1/M) (q*z)‖ := by
    calc
      q ≤ 4*(q*z) := by linarith [mul_le_mul_of_nonneg_left hz.1 hq.le]
      _ ≤ _ := mul_le_mul h₄ hu hqz.le (by positivity)
  rw [kernelFactor,norm_mul,norm_inv,norm_wave,inv_one,mul_one,
    zpow_neg,norm_inv,show (2:ℤ) = ((2:ℕ):ℤ) by rfl,zpow_natCast,norm_pow]
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,
    abs_of_pos hb',Complex.norm_ofNat]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hq.le hlo 2)

#print axioms weyl_gaussian_columns
#print axioms kernel_scaled
#print axioms kernelFactor_bound
end Flandrin.OpposingCutoff.Small
