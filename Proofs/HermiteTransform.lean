module
public import PhysicalGenerating
public import Mathlib.Analysis.Fourier.FourierTransform

@[expose] public section

/-!
# Testing an arbitrary L² function against the entire generating packet

Absolute integrability of the expansion follows from the scalar weight sum
and a product bound uniform in the Hermite index. Imaginary packet arguments
encode the Fourier transform of the Gaussian-windowed function.
-/
noncomputable section
namespace Wigner.Fock
open MeasureTheory Filter Topology Real FourierTransform
open scoped ComplexConjugate

def coherent (h : ℝ) (u : ℂ) (x : ℝ) : ℂ :=
  ((√(√(π*h)) : ℝ) : ℂ)⁻¹ * packet h x u

theorem hermite_zero_eq (h x : ℝ) :
    hermite h 0 x = ((√(√(π*h)) : ℝ) : ℂ)⁻¹ * Complex.exp ((-(x^2/(2*h)) : ℝ) : ℂ) := by
  simp [hermite, coeff, packet]

theorem hermite_zero_ne {h : ℝ} (hh : 0 < h) (x : ℝ) : hermite h 0 x ≠ 0 := by
  rw [hermite_zero_eq]
  exact mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))) (Complex.exp_ne_zero _)

theorem hermite_zero_bound (h : ℝ) (x : ℝ) (hh : 0 < h) :
    ‖hermite h 0 x‖ ≤ (√(√(π*h)))⁻¹ := by
  rw [hermite_zero_eq, norm_mul, norm_inv, Complex.norm_of_nonneg (sqrt_nonneg _),
      Complex.norm_exp, Complex.ofReal_re]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by simp; positivity))

theorem hermite_inner_eq {h : ℝ} (hh : 0 < h) (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    inner ℂ (hermiteLp hh n) f = ∫ x : ℝ, f x * hermite h n x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(hermite_memLp hh n).coeFn_toLp] with x hx
  rw [hermiteLp, hx, RCLike.inner_apply, hermite_real]

theorem coherent_integral_hasSum {h : ℝ} (hh : 0 < h) (u : ℂ)
    (f : Lp ℂ 2 (volume : Measure ℝ)) :
    HasSum (fun n => weight u n * inner ℂ (hermiteLp hh n) f)
      (∫ x : ℝ, f x * coherent h u x) := by
  let F := fun (n : ℕ) (x : ℝ) => weight u n * (f x * hermite h n x)
  have hF (n : ℕ) : Integrable (F n) :=
    ((Lp.memLp f).integrable_mul (hermite_memLp hh n)).const_mul _
  have hfi := (memLp_two_iff_integrable_sq_norm (Lp.memLp f).aestronglyMeasurable).mp (Lp.memLp f)
  have hFi : Summable (fun n => ∫ x, ‖F n x‖) := by
    apply ((weight_summable u).mul_right ((∫ x : ℝ, ‖f x‖^2) + 1)).of_nonneg_of_le
      (fun _ => integral_nonneg fun _ => norm_nonneg _)
    intro n
    have hH := (memLp_two_iff_integrable_sq_norm (hermite_memLp hh n).aestronglyMeasurable).mp (hermite_memLp hh n)
    refine (integral_mono (hF n).norm ((hfi.add hH).const_mul ‖weight u n‖) ?_).trans ?_
    · intro x
      simp only [F, Pi.add_apply, norm_mul]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [sq_nonneg (‖f x‖ - ‖hermite h n x‖),
          sq_nonneg ‖f x‖, sq_nonneg ‖hermite h n x‖]) (norm_nonneg _)
    · simp only [Pi.add_apply]
      rw [integral_const_mul, integral_add hfi hH, hermite_mass hh]
  have hsum (x : ℝ) : ∑' n, F n x = f x * coherent h u x := by
    apply HasSum.tsum_eq
    apply ((hermite_hasSum h x u).mul_left (f x)).congr_fun
    intro n
    simp only [F, weight]
    ring
  have hi := hasSum_integral_of_summable_integral_norm hF hFi
  simp_rw [hsum] at hi
  apply hi.congr_fun
  intro n
  unfold F
  rw [integral_const_mul, hermite_inner_eq]

theorem coherent_vanishes {h : ℝ} (hh : 0 < h) (u : ℂ)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : ∀ n, inner ℂ (hermiteLp hh n) f = 0) :
    (∫ x : ℝ, f x * coherent h u x) = 0 := by
  have H := (coherent_integral_hasSum hh u f).tsum_eq.symm
  simpa only [hf, mul_zero, tsum_zero] using H

def frequency (h ξ : ℝ) : ℂ := ((-2*π*ξ / √(2/h) : ℝ):ℂ) * Complex.I

theorem coherent_frequency {h : ℝ} (hh : 0 < h) (ξ x : ℝ) :
    coherent h (frequency h ξ) x =
      Complex.exp (-(frequency h ξ)^2/2) *
      (Complex.exp ((-2*π*x*ξ : ℝ) * (Complex.I : ℂ)) * hermite h 0 x) := by
  have he : (((√(2/h)*x : ℝ):ℂ) * frequency h ξ) =
      ((-2 * π*x*ξ : ℝ):ℂ) * Complex.I := by
    rw [frequency, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    field_simp
  rw [hermite_zero_eq, coherent, packet, he, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
    neg_div]
  ring

theorem fourier_window_vanishes {h : ℝ} (hh : 0 < h)
    {f : Lp ℂ 2 (volume : Measure ℝ)} (hf : ∀ n, inner ℂ (hermiteLp hh n) f = 0) :
    𝓕 (fun x : ℝ => f x * hermite h 0 x) = 0 := by
  funext ξ
  rw [Real.fourier_real_eq_integral_exp_smul, Pi.zero_apply]
  apply mul_left_cancel₀ (Complex.exp_ne_zero (-(frequency h ξ)^2/2))
  rw [mul_zero, ← coherent_vanishes hh (frequency h ξ) hf, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [coherent_frequency hh, smul_eq_mul]
  ring

#print axioms coherent_integral_hasSum
#print axioms fourier_window_vanishes
end Wigner.Fock
