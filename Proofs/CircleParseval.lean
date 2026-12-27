module
public import FockCoefficient
public import Mathlib.Analysis.Complex.TaylorSeries

@[expose] public section

/-!
# Parseval on a circle for entire functions

Expand only the conjugated factor.  Cauchy's formula evaluates its
pairing with the original function term by term.  Absolute convergence
on each circle is controlled by the Taylor expansion at a real point.
-/
noncomputable section

namespace Wigner.Fock
open Complex Real Set MeasureTheory
open scoped ComplexConjugate

theorem hasSum_coeff {f : ℂ → ℂ} (hf : Differentiable ℂ f) (z : ℂ) :
    HasSum (fun n => coeff f n * z ^ n) (f z) := by
  apply (Complex.hasSum_taylorSeries_of_entire hf 0 z).congr_fun
  intro n
  simp only [coeff, smul_eq_mul, sub_zero]
  ring

theorem mono_pair {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ) {r : ℝ} (hr : 0 < r) :
    circleAverage (fun z => conj (coeff f n * z ^ n) * f z) 0 r =
      ((‖coeff f n‖ ^ 2 * r ^ (2*n) : ℝ) : ℂ) := by
  have hZ (z : ℂ) (hz : ‖z‖ = r) : conj (z ^ n) = (r : ℂ) ^ (2*n) * (z ^ n)⁻¹ := by
    have hne : z ≠ 0 := norm_pos_iff.mp (hz.symm ▸ hr)
    rw [← div_eq_mul_inv, eq_div_iff (pow_ne_zero n hne), Complex.conj_mul', norm_pow, hz,
      ofReal_pow, ← pow_mul, Nat.mul_comm]
  calc
    _ = circleAverage (fun z : ℂ => (conj (coeff f n) * (r : ℂ) ^ (2*n)) •
          ((z ^ n)⁻¹ • f z)) 0 r := by
      apply circleAverage_congr_sphere
      intro z hz
      have he := (mem_sphere_zero_iff_norm.mp hz).trans (abs_of_pos hr)
      dsimp only
      rw [map_mul, hZ z he, smul_eq_mul, smul_eq_mul]
      ring
    _ = _ := by
      rw [circleAverage_fun_smul, coeff_circle hf n hr, smul_eq_mul, mul_right_comm,
        Complex.conj_mul', ofReal_mul, ofReal_pow, ofReal_pow]

theorem circle_parseval {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r : ℝ} (hr : 0 < r) :
    HasSum (fun n : ℕ => ‖coeff f n‖ ^ 2 * r ^ (2*n)) (circleAverage (fun z => ‖f z‖ ^ 2) 0 r) := by
  let u := circleMap 0 r
  let F := fun (n : ℕ) (t : ℝ) => conj (coeff f n * (u t) ^ n) * f (u t)
  let a := fun n : ℕ => ‖coeff f n * (r : ℂ) ^ n‖
  let g := fun t : ℝ => ((‖f (u t)‖ ^ 2 : ℝ) : ℂ)
  have hcont : Continuous u := continuous_circleMap 0 r
  have hc : Continuous (fun t => f (u t)) := hf.continuous.comp hcont
  have sa : Summable a := (hasSum_coeff hf (r : ℂ)).summable.norm
  have hsum (t : ℝ) : HasSum (fun n => F n t) (g t) := by
    have H := ((hasSum_coeff hf (u t)).map conjCLE conjCLE.continuous).mul_right (f (u t))
    change HasSum (fun n => F n t) (conj (f (u t)) * f (u t)) at H
    rw [Complex.conj_mul', ← ofReal_pow] at H
    exact H
  have h : HasSum (fun n => ∫ t in 0..2*π, F n t) (∫ t in 0..2*π, g t) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n t => a n * ‖f (u t)‖)
    · intro n
      exact ((conjCLE.continuous.comp (continuous_const.mul (hcont.pow n))).mul hc).aestronglyMeasurable
    · intro n
      filter_upwards with t _
      simp [F, a, u, norm_circleMap_zero]
    · filter_upwards with t _
      exact sa.mul_right _
    · simp_rw [tsum_mul_right]
      exact (continuous_const.mul hc.norm).intervalIntegrable _ _
    · filter_upwards with t _
      exact hsum t
  have hi : CircleIntegrable (fun z => ‖f z‖ ^ 2) 0 r :=
    (hf.continuous.norm.pow 2).continuousOn.circleIntegrable hr.le
  apply Complex.hasSum_ofReal.mp
  change HasSum _ (ofRealCLM (circleAverage (fun z => ‖f z‖ ^ 2) 0 r))
  rw [← ofRealCLM.circleAverage_comp_comm hi]
  apply (h.const_smul ((2 * π)⁻¹ : ℝ)).congr_fun
  intro n
  exact (mono_pair hf n hr).symm

#print axioms circle_parseval

end Wigner.Fock
