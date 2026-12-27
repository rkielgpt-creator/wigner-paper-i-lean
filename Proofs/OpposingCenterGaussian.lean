module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import OpposingCutoffMultiplier
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
Paper I supplement §6.2. The four-dimensional Gaussian with quadratic
and arbitrary linear phase. This estimate will be integrated against
positive Gamma densities to give the rational-weight Gram bound.
-/
noncomputable section
namespace Flandrin.OpposingCenter
open MeasureTheory Real Set GaussianFourier
open Flandrin.OpposingCutoff
open scoped RealInnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def gaussian (s a : ℝ) (w v : V) : ℂ :=
  Complex.exp (-((s:ℂ) - a * Complex.I) * (↑‖v‖:ℂ)^2 + Complex.I * ↑⟪w,v⟫)

theorem gaussian_re (s a : ℝ) : ((s:ℂ) - a * Complex.I).re = s := by simp

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem gaussian_eq (s a : ℝ) (w v : V) :
    gaussian s a w v = ↑(Real.exp (-s*‖v‖^2)) * wave (a*‖v‖^2 + ⟪w,v⟫) := by
  rw [gaussian,wave,Complex.ofReal_exp,← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_add]
  ring

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem norm_gaussian (s a : ℝ) (w v : V) :
    ‖gaussian s a w v‖ = Real.exp (-s*‖v‖^2) := by
  rw [gaussian_eq,norm_mul,norm_wave,mul_one,Complex.norm_of_nonneg (Real.exp_pos _).le]

theorem gaussian_integrable {s : ℝ} (hs : 0 < s) (a : ℝ) (w : V) :
    Integrable (gaussian s a w) :=
  integrable_cexp_neg_mul_sq_norm_add ((gaussian_re s a).symm ▸ hs) Complex.I w

theorem gaussian_mass (hd : Module.finrank ℝ V = 4) {s : ℝ} (hs : 0 < s) (a : ℝ) (w : V) :
    (∫ v, ‖gaussian s a w v‖) = π^2 / s^2 := by
  simp only [norm_gaussian]
  rw [integral_rexp_neg_mul_sq_norm hs,hd]
  norm_num [show (4:ℝ)/2 = 2 by norm_num,div_pow]

theorem shifted_le {b : ℂ} (hb : 0 < b.re) (r : ℝ) :
    ‖Complex.exp (Complex.I^2 * (r:ℂ)^2 / (4*b))‖ ≤ 1 := by
  have h : 0 ≤ (4*b).re := by simp; positivity
  rw [Complex.norm_exp,Real.exp_le_one_iff,Complex.I_sq,neg_one_mul,
    ← Complex.ofReal_pow,← Complex.ofReal_neg,Complex.div_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,zero_div,add_zero]
  exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) h) (Complex.normSq_nonneg _)

theorem gaussian_bound (hd : Module.finrank ℝ V = 4) {s : ℝ} (hs : 0 < s)
    (a : ℝ) (w : V) :
    ‖∫ v, gaussian s a w v‖ ≤ π^2 / (s^2+a^2) := by
  let b : ℂ := (s:ℂ) - a * Complex.I
  have hb : 0 < b.re := by rw [show b.re = s from gaussian_re s a]; exact hs
  have he : ‖b‖^2 = s^2+a^2 := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
    simp [b,sq]
  unfold gaussian
  rw [integral_cexp_neg_mul_sq_norm_add hb,hd]
  have hpow : (↑(4:ℕ)/2:ℂ) = (2:ℂ) := by norm_num
  rw [hpow,Complex.cpow_ofNat,norm_mul,norm_pow,norm_div,Complex.norm_of_nonneg pi_pos.le,
    div_pow,he]
  exact mul_le_of_le_one_right (by positivity) (shifted_le hb _)

#print axioms gaussian_integrable
#print axioms gaussian_mass
#print axioms gaussian_bound
end Flandrin.OpposingCenter
