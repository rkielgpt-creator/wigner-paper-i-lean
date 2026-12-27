module
public import PaperOneTrapassoSineTail
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Exact Abel regularization of the scalar sine integral

Independent derivation of the Dirichlet integral value needed by
Trapasso Proposition 3.2 (arXiv:2612.40076v1, PDF p.6): use sinc as an
average of cosines, an absolutely integrable product Fubini step, the
actual Laplace exponential integral, and the elementary arctangent
primitive. The positive damping parameter is arbitrary. No improper
undamped integral or graph operator is assumed.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Set MeasureTheory Filter
open scoped Interval Topology

/-- sinc is the exact average of cosines, including the removable zero. -/
theorem sinc_eq_cosineAverage_dot (t : ℝ) : Real.sinc t = ∫ s in 0..1, Real.cos (s*t) := by
  by_cases ht : t = 0
  · simp [ht]
  · rw [Real.sinc_of_ne_zero ht,intervalIntegral.integral_comp_mul_right Real.cos ht,
      zero_mul,one_mul,integral_cos,Real.sin_zero,sub_zero,smul_eq_mul,
      div_eq_mul_inv,mul_comm]

/-- Actual cosine Laplace integral, through the existing complex
exponential improper-integral theorem. -/
theorem dampedCosine_Ioi_dot {r : ℝ} (hr : 0 < r) (s : ℝ) :
    (∫ t in Ioi (0:ℝ), Real.exp (-r*t)*Real.cos (s*t)) = r/(r^2+s^2) := by
  let a : ℂ := -(r:ℂ) + (s:ℂ)*Complex.I
  have ha : a.re < 0 := by simpa [a,Complex.mul_re] using neg_neg_of_pos hr
  have hi : IntegrableOn (fun t : ℝ => Complex.exp (a*t)) (Ioi (0:ℝ)) :=
    integrableOn_exp_mul_complex_Ioi ha 0
  have hE : (∫ t in Ioi (0:ℝ), Complex.exp (a*t)) = -1/a := by
    simpa using integral_exp_mul_complex_Ioi ha 0
  have he (t : ℝ) : (Complex.exp (a*t)).re =
      Real.exp (-r*t)*Real.cos (s*t) := by
    simp [Complex.exp_re,a,Complex.mul_re,Complex.mul_im]
  calc
    _ = ∫ t in Ioi (0:ℝ), (Complex.exp (a*t)).re := by simp_rw [he]
    _ = (∫ t in Ioi (0:ℝ), Complex.exp (a*t)).re := by
      simpa only [RCLike.re_to_complex] using (integral_re hi)
    _ = (-1/a).re := by rw [hE]
    _ = _ := by
      simp [a,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]

/-- Exact Abel-damped sinc integral. Fubini is justified by the genuine
integrable positive damping on the half-line times a finite interval. -/
theorem dampedSinc_arctan_dot {r : ℝ} (hr : 0 < r) :
    (∫ t in Ioi (0:ℝ), Real.exp (-r*t)*Real.sinc t) = Real.arctan (1/r) := by
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let ν := (volume : Measure ℝ).restrict (Ioc (0:ℝ) 1)
  let F (t s : ℝ) : ℝ := Real.exp (-r*t)*Real.cos (s*t)
  have hE : Integrable (fun t : ℝ => Real.exp (-r*t)) μ :=
    integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0
  have hOne : Integrable (fun _s : ℝ => (1:ℝ)) ν := by
    change IntegrableOn (fun _s : ℝ => (1:ℝ)) (Ioc (0:ℝ) 1) volume
    exact integrableOn_const (by simp [Real.volume_Ioc])
  have hF : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply (hE.mul_prod hOne).mono'
    · have hc : Continuous (Function.uncurry F) := by unfold F Function.uncurry;fun_prop
      exact hc.aestronglyMeasurable
    · filter_upwards with z
      change ‖Real.exp (-r*z.1)*Real.cos (z.2*z.1)‖ ≤ Real.exp (-r*z.1)*1
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (Real.exp_pos _).le
  calc
    _ = ∫ t, Real.exp (-r*t)*Real.sinc t ∂μ := rfl
    _ = ∫ t, ∫ s, F t s ∂ν ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      unfold F
      rw [integral_const_mul,sinc_eq_cosineAverage_dot,
        intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    _ = ∫ s, ∫ t, F t s ∂μ ∂ν := integral_integral_swap hF
    _ = ∫ s, r/(r^2+s^2) ∂ν := by
      apply integral_congr_ae
      filter_upwards with s
      exact dampedCosine_Ioi_dot hr s
    _ = ∫ s in (0:ℝ)..1, r/(r^2+s^2) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    _ = _ := by rw [integral_div_sq_add_sq,zero_div,Real.arctan_zero,sub_zero]

#print axioms sinc_eq_cosineAverage_dot
#print axioms dampedCosine_Ioi_dot
#print axioms dampedSinc_arctan_dot
end Wigner.PaperOneTrapasso
