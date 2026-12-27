module
public import FockCoefficient

@[expose] public section

/-!
# Projection on the unit circle and the exchange with real integration
-/

noncomputable section
namespace Wigner.Fock
open Complex Real Set MeasureTheory
open scoped ComplexConjugate

/-- The n-th Fourier mode on the unit circle. -/
def project (n : ℕ) (f : ℂ → ℂ) : ℂ :=
  circleAverage (fun z => conj z ^ n * f z) 0 1

theorem project_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) :
    project n f = coeff f n := by
  rw [← coeff_circle hf n zero_lt_one]
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hz
  simp [← Complex.inv_eq_conj hn, inv_pow]

theorem project_mul (n : ℕ) (a : ℂ) (f : ℂ → ℂ) :
    project n (fun z => a * f z) = a * project n f := by
  unfold project
  rw [← smul_eq_mul, ← circleAverage_fun_smul]
  apply circleAverage_congr_sphere
  intro z _
  dsimp only
  rw [smul_eq_mul, mul_left_comm]

theorem project_linear_exp (n : ℕ) (a : ℂ) :
    project n (fun z => Complex.exp (a*z)) = a ^ n / n.factorial := by
  have hd (m : ℕ) : iteratedDeriv m (fun z => Complex.exp (a*z)) =
      (fun z => a ^ m * Complex.exp (a*z)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ, ih]
      funext z
      have he := (((hasDerivAt_id' z).const_mul a).cexp.const_mul (a ^ m)).deriv
      rw [he]
      ring
  rw [project_coeff (by fun_prop), coeff, hd]
  simp

theorem project_real {f : ℂ → ℂ} (hf : Continuous f) (hc : ∀ z, f (conj z) = conj (f z))
    (n : ℕ) : conj (project n f) = project n f := by
  let g := fun z => conj z ^ n * f z
  have hg : Continuous g := (conjCLE.continuous.pow n).mul hf
  have hi := hg.continuousOn.circleIntegrable (c := 0) zero_le_one
  change conjCLE.toContinuousLinearMap (circleAverage g 0 1) = circleAverage g 0 1
  rw [← conjCLE.toContinuousLinearMap.circleAverage_comp_comm hi]
  apply Eq.trans _ (circleAverage_zero_one_congr_inv (f := g))
  apply circleAverage_congr_sphere
  intro z hz
  have hn : ‖z‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hz
  change conj (g z) = g z⁻¹
  simp [g, Complex.inv_eq_conj hn, hc]

theorem project_bound {f : ℂ → ℂ} (hf : Continuous f) {M : ℝ} (h : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ M)
    (n : ℕ) : ‖project n f‖ ≤ M := by
  have hc : Continuous (fun z => ‖conj z ^ n * f z‖) :=
    ((conjCLE.continuous.pow n).mul hf).norm
  apply norm_circleAverage_le_circleAverage_norm.trans
  apply circleAverage_mono_on_of_le_circle (hc.continuousOn.circleIntegrable zero_le_one)
  intro z hz
  have hn : ‖z‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hz
  simpa only [norm_mul, norm_pow, norm_conj, hn, one_pow, one_mul] using h z hn

theorem project_continuous {f : ℝ → ℂ → ℂ} (hf : Continuous (Function.uncurry f)) (n : ℕ) :
    Continuous (fun y => project n (f y)) := by
  let F := fun (y t : ℝ) => conj (circleMap 0 1 t) ^ n * f y (circleMap 0 1 t)
  have hc : Continuous (Function.uncurry F) := by
    have cu := (continuous_circleMap 0 1).comp (continuous_snd (X := ℝ))
    exact ((conjCLE.continuous.comp cu).pow n).mul (hf.comp (continuous_fst.prodMk cu))
  exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) hc 0 (2*π)).const_smul ((2*π)⁻¹ : ℝ)

/-- The real integration takes place with respect to ordinary Lebesgue measure.
Only the bounds at unit complex parameter values are needed for Fubini. -/
theorem project_integral {f : ℂ → ℝ → ℂ} (hf : Continuous (Function.uncurry f))
    {g : ℝ → ℝ} (hg : Integrable g) (hb : ∀ z, ‖z‖ = 1 → ∀ y, ‖f z y‖ ≤ g y) (n : ℕ) :
    project n (fun z => ∫ y, f z y) = ∫ y, project n (fun z => f z y) := by
  let F := fun (t y : ℝ) => conj (circleMap 0 1 t) ^ n * f (circleMap 0 1 t) y
  have hc : Continuous (Function.uncurry F) := by
    have cu := (continuous_circleMap 0 1).comp (continuous_fst (Y := ℝ))
    exact ((conjCLE.continuous.comp cu).pow n).mul (hf.comp (cu.prodMk continuous_snd))
  have hi : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 (2*π))).prod volume) := by
    apply (hg.comp_snd _).mono' hc.aestronglyMeasurable
    filter_upwards with p
    have hn : ‖circleMap 0 1 p.1‖ = 1 := by simp
    simpa only [F, Function.uncurry, norm_mul, norm_pow, norm_conj, hn, one_pow, one_mul]
      using hb (circleMap 0 1 p.1) hn p.2
  unfold project circleAverage
  simp_rw [intervalIntegral.integral_of_le two_pi_pos.le, ← integral_const_mul]
  rw [integral_integral_swap hi, integral_smul]

#print axioms project_integral
end Wigner.Fock
