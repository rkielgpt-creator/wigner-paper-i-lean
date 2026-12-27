module
public import Funique
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace Flandrin
open Complex MeasureTheory GaussianFourier
open scoped FourierTransform RealInnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
def vacuumWindow (x : V) : ℂ := Real.exp (-(‖x‖^2)/2)
theorem window_memLp : MemLp (vacuumWindow (V:=V)) 2 volume := by
  apply (memLp_two_iff_integrable_sq_norm (by unfold vacuumWindow; fun_prop)).mpr
  have H := (integrable_cexp_neg_mul_sq_norm_add (by norm_num : 0<(1:ℂ).re) (0:ℂ) (0:V)).norm
  simp only [zero_mul,add_zero,Complex.norm_exp,neg_one_mul,Complex.neg_re,← Complex.ofReal_pow,Complex.ofReal_re] at H
  convert! H using 1
  ext x
  change ‖((Real.exp (-(‖x‖^2)/2):ℝ):ℂ)‖ ^ 2 = Real.exp (-‖x‖^2)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_natCast_mul]
  congr 1
  ring
/-- The modulated vacuum packets are total in the actual physical L² space: any
L² function with zero pairings against every Gaussian-windowed real frequency
is zero almost everywhere. This does not assume Hermite completeness. -/
theorem modulated_vacuum_total (f : V → ℂ) (hf : MemLp f 2 volume)
    (h : ∀ ξ : V, (∫ x, Complex.exp (((-2*Real.pi*⟪x,ξ⟫:ℝ):ℂ)*I) *
        vacuumWindow x * f x) = 0) : ∀ᵐ x, f x=0 := by
  have hg := ae_zero_of_fourier_zero (vacuumWindow * f) (window_memLp.integrable_mul hf) (by
    intro ξ
    rw [Real.fourier_eq']
    simpa only [smul_eq_mul,Pi.mul_apply,mul_assoc] using h ξ)
  filter_upwards [hg] with x hx
  exact (mul_eq_zero.mp hx).resolve_left (by simp [vacuumWindow,Real.exp_ne_zero])
#print axioms modulated_vacuum_total
end
end Flandrin
