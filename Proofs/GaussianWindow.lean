module
public import HermiteRotation
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

/-!
# Entire Fourier transform of a Gaussian-windowed wave

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's walk.tex 99-105 at 50318aed. We use Account 5's physical
wave space (HermiteRotation) and ground-state formula (HermiteTransform).

On each bounded set of complex Laplace parameters, a wider Gaussian
controls the kernel and its derivative. Cauchy-Schwarz against the wave
then justifies differentiation under the integral.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Real MeasureTheory FourierTransform Filter Topology

private def windowMajorant (h R : ℝ) (f : WaveSpace) (x : ℝ) : ℝ :=
  ‖f x‖ * ((√(√(π*h)))⁻¹ * exp (h*(R+1)^2) * exp (-(1/(4*h)) * x^2))

private theorem windowMajorant_integrable {h : ℝ} (hh : 0 < h) (R : ℝ) (f : WaveSpace) :
    Integrable (windowMajorant h R f) := by
  have hg : MemLp (fun x : ℝ => exp (-(1/(4*h)) * x^2)) 2 := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    refine (integrable_exp_neg_mul_sq (show 0 < 1/(2*h) by positivity)).congr ?_
    filter_upwards with x
    rw [sq (exp _), ← exp_add]
    congr 1
    ring
  exact (Lp.memLp f).norm.integrable_mul (hg.const_mul ((√(√(π*h)))⁻¹ * exp (h*(R+1)^2)))

/-- The extra exponential absorbs the factor |x| from differentiation. -/
private theorem windowMajorant_bound {h R : ℝ} (hh : 0 < h) (f : WaveSpace)
    (x : ℝ) {z : ℂ} (hz : ‖z‖ ≤ R) :
    exp |x| * ‖Complex.exp (z * x) * (f x * hermite h 0 x)‖ ≤ windowMajorant h R f x := by
  have hlin : (z * ↑x).re ≤ R * |x| := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hz (abs_nonneg _)
  have he : |x| + (z * ↑x).re + -(x^2/(2*h)) ≤ h*(R+1)^2 + -(1/(4*h)) * x^2 := by
    apply (add_le_add_left (add_le_add_right hlin |x|) (-(x^2/(2*h)))).trans
    have hs := sq_nonneg (|x| - 2*h*(R+1))
    rw [sub_sq, sq_abs] at hs
    field_simp
    nlinarith only [hs]
  rw [windowMajorant, hermite_zero_eq, norm_mul, norm_mul, norm_mul, norm_inv,
    Complex.norm_of_nonneg (sqrt_nonneg _), Complex.norm_exp, Complex.norm_exp,
    Complex.ofReal_re]
  have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he)
    (show 0 ≤ ‖f x‖ * (√(√(π*h)))⁻¹ by positivity)
  rw [exp_add, exp_add, exp_add] at hmul
  convert hmul using 1 <;> ring

private theorem windowLaplace_differentiable {h : ℝ} (hh : 0 < h) (f : WaveSpace) :
    Differentiable ℂ (fun z : ℂ => ∫ x : ℝ, Complex.exp (z*x) * (f x * hermite h 0 x)) := by
  let G := fun (z : ℂ) (x : ℝ) => Complex.exp (z*x) * (f x * hermite h 0 x)
  let G' := fun (z : ℂ) (x : ℝ) => (x : ℂ) * G z x
  have hm (z : ℂ) : AEStronglyMeasurable (G z) volume :=
    (show Continuous (fun x : ℝ => Complex.exp (z*x)) by fun_prop).aestronglyMeasurable.mul
      ((Lp.memLp f).integrable_mul (hermite_memLp hh 0)).aestronglyMeasurable
  intro z₀
  let R := ‖z₀‖ + 1
  have hz₀ : ‖z₀‖ < R := lt_add_one _
  have hs : {z : ℂ | ‖z‖ < R} ∈ 𝓝 z₀ := (isOpen_lt continuous_norm continuous_const).mem_nhds hz₀
  have hb := windowMajorant_integrable hh R f
  have hi : Integrable (G z₀) := by
    apply hb.mono' (hm z₀)
    filter_upwards with x
    exact (le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp (abs_nonneg x))).trans
      (windowMajorant_bound hh f x hz₀.le)
  have hm' : AEStronglyMeasurable (G' z₀) volume :=
    Complex.continuous_ofReal.aestronglyMeasurable.mul (hm z₀)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') hs
    (Eventually.of_forall hm) hi hm' ?_ hb ?_).2.differentiableAt
  · filter_upwards with x
    intro z hz
    rw [show G' z x = (x : ℂ) * G z x from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hx : |x| ≤ exp |x| := (lt_add_one _).le.trans (Real.add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_right hx (norm_nonneg _)).trans
      (windowMajorant_bound hh f x (le_of_lt hz))
  · filter_upwards with x
    intro z _
    have hd := ((hasDerivAt_id' z).mul_const (x : ℂ)).cexp.mul_const (f x * hermite h 0 x)
    simpa only [G', G, one_mul, mul_assoc, mul_left_comm (x : ℂ)] using hd

/-- The normalized Gaussian window of an arbitrary L² wave has an entire Fourier transform. -/
theorem gaussian_fourier_entire {h : ℝ} (hh : 0 < h) (f : WaveSpace) :
    ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F Set.univ ∧
      ∀ ξ : ℝ, F ξ = 𝓕 (fun x : ℝ => f x * hermite h 0 x) ξ := by
  let g := fun z : ℂ => ((-2 * π : ℝ) : ℂ) * z * Complex.I
  have hg : Differentiable ℂ g := by unfold g; fun_prop
  refine ⟨_, fun z _ => ((windowLaplace_differentiable hh f).comp hg).analyticAt z, ?_⟩
  intro ξ
  rw [Function.comp_apply, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  rw [smul_eq_mul, show g ξ * (x : ℂ) = ↑(-2 * π * x * ξ) * Complex.I by
    unfold g
    push_cast
    ring]

#print axioms gaussian_fourier_entire
end Wigner.Walk
