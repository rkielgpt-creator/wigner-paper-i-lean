module
public import CircleProjection
public import CircleParseval
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-!
# Normalized physical Hermite wave functions and a uniform integrable bound

The ground-state factor (πh)^(-1/4) is inserted after Taylor extraction.
-/
noncomputable section
namespace Wigner.Fock

open Real Complex MeasureTheory
open scoped ComplexConjugate

/-- The unnormalized Hermite generating packet at position x. -/
def packet (h x : ℝ) (u : ℂ) : ℂ :=
  Complex.exp (((-(x^2/(2*h)) : ℝ) : ℂ) + ((√(2/h)*x : ℝ) : ℂ) * u - u^2/2)

theorem packet_entire (h x : ℝ) : Differentiable ℂ (packet h x) := by
  unfold packet
  fun_prop

theorem packet_real (h x : ℝ) (n : ℕ) : conj (coeff (packet h x) n) = coeff (packet h x) n := by
  rw [← project_coeff (packet_entire h x)]
  apply project_real (packet_entire h x).continuous
  intro u
  simp [packet, ← Complex.exp_conj, map_ofNat]

/-- The normalized n-th Hermite wave function in Planck units h. -/
def hermite (h : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ((√(n.factorial : ℝ) / √(√(π*h)) : ℝ) : ℂ) * coeff (packet h x) n

theorem hermite_hasSum (h x : ℝ) (u : ℂ) :
    HasSum (fun n : ℕ => u^n / (√(n.factorial : ℝ) : ℂ) * hermite h n x)
      (((√(√(π*h)) : ℝ) : ℂ)⁻¹ * packet h x u) := by
  apply ((hasSum_coeff (packet_entire h x) u).mul_left _).congr_fun
  intro n
  have hne : (√(n.factorial : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (show √(n.factorial : ℝ) ≠ 0 by positivity)
  rw [hermite, ofReal_div, div_eq_mul_inv, div_eq_mul_inv]
  field_simp

theorem hermite_real (h x : ℝ) (n : ℕ) : conj (hermite h n x) = hermite h n x := by
  rw [hermite, map_mul, conj_ofReal, packet_real]

theorem packet_bound {h : ℝ} (hh : 0 < h) (x : ℝ) {u : ℂ} (hu : ‖u‖ = 1) :
    ‖packet h x u‖ ≤ Real.exp (3 - x^2 / (4*h)) := by
  have hu₁ : u.re ^ 2 ≤ 1 := by
    have h₁ := Complex.abs_re_le_norm u
    rw [hu] at h₁
    simpa using (sq_le_sq (b := (1 : ℝ))).mpr (by simpa using h₁)
  have hu₂ : -1 ≤ (u ^ 2).re := by
    have h₂ := Complex.abs_re_le_norm (u ^ 2)
    rw [norm_pow, hu, one_pow] at h₂
    exact (abs_le.mp h₂).1
  have hsq : (√(2/h) * x)^2 = 2 * x^2 / h := by
    rw [mul_pow, sq_sqrt (by positivity)]
    ring
  have hlin : √(2/h)*x*u.re ≤ x^2 / (4*h) + 2 := by
    have he : x^2 / (4*h) = (2*x^2/h)/8 := by ring
    rw [he, ← hsq]
    linarith only [sq_nonneg (√(2/h)*x - 4*u.re), hu₁]
  rw [packet, Complex.norm_exp, exp_le_exp]
  simp only [sub_re, add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    Complex.div_ofNat_re]
  rw [show x^2/(2*h) = 2*(x^2/(4*h)) by ring]
  linarith only [hlin, hu₂]

/-- The oscillatory phase of the Wigner transform. -/
def oscillation (h p y : ℝ) : ℂ := Complex.exp (-((p*y/h : ℝ) : ℂ) * I)

theorem oscillation_norm (h p y : ℝ) : ‖oscillation h p y‖ = 1 := by
  simp [oscillation, Complex.norm_exp]

def kernel (h q p : ℝ) (u v : ℂ) (y : ℝ) : ℂ :=
  oscillation h p y * packet h (q+y/2) u * packet h (q-y/2) v

def bound (h y : ℝ) : ℝ := Real.exp 6 * Real.exp (-(1/(8*h)) * y^2)

theorem bound_integrable {h : ℝ} (hh : 0 < h) : Integrable (bound h) :=
  (integrable_exp_neg_mul_sq (show 0 < 1/(8*h) by positivity)).const_mul _

theorem kernel_bound {h : ℝ} (hh : 0 < h) (q p : ℝ) {u v : ℂ} (hu : ‖u‖ = 1)
    (hv : ‖v‖ = 1) (y : ℝ) : ‖kernel h q p u v y‖ ≤ bound h y := by
  rw [kernel, norm_mul, norm_mul, oscillation_norm, one_mul]
  refine (mul_le_mul (packet_bound hh _ hu) (packet_bound hh _ hv)
    (norm_nonneg _) (Real.exp_pos _).le).trans ?_
  rw [bound, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  field_simp
  nlinarith only [sq_nonneg q]

theorem packet_coeff_continuous (h : ℝ) (m : ℕ) :
    Continuous (fun x => coeff (packet h x) m) := by
  simp_rw [← project_coeff (packet_entire h _)]
  apply project_continuous
  unfold Function.uncurry packet
  fun_prop

#print axioms hermite_hasSum
#print axioms kernel_bound

end Wigner.Fock
