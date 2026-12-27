module
public import HermitePackets
public import AngularGain
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

@[expose] public section

/-!
# The literal Wigner integral of the generating packets

Both parameters are complex.  The second packet parameter is independent,
which is valid for computing cross terms since its Taylor coefficients are real.
-/
noncomputable section
namespace Wigner.Fock

open Complex MeasureTheory Real
open scoped ComplexConjugate

def coordinate (q p : ℝ) : ℂ := (q : ℂ) + (p : ℂ) * I

theorem coordinate_sq (q p : ℝ) : ‖coordinate q p‖ ^ 2 = q^2+p^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [coordinate, sq]

theorem packet_quad (h q p y : ℝ) (u v : ℂ) :
    kernel h q p u v y =
    Complex.exp ((-1/(4*(h:ℂ))) * (y:ℂ)^2 +
      ((√(2/h):ℂ)/2*(u-v) - (p:ℂ)/h*I) * y +
      (-(q:ℂ)^2/h + (√(2/h):ℂ)*q*(u+v) - (u^2+v^2)/2)) := by
  unfold kernel oscillation packet
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem packet_exp {h : ℝ} (hh : 0 < h) (q p : ℝ) (u v : ℂ) :
    (-(q:ℂ)^2/h + (√(2/h):ℂ)*q*(u+v) - (u^2+v^2)/2)
      - ((√(2/h):ℂ)/2*(u-v) - (p:ℂ)/h*I)^2 / (4 * (-1/(4*(h:ℂ)))) =
    (-((‖phase h (coordinate q p)‖ ^ 2 / 2 : ℝ) : ℂ) + conj (phase h (coordinate q p)) * u)
      + (phase h (coordinate q p) - u) * v := by
  have hn : (h:ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have ht : (√(2/h):ℂ)^2 = 2/(h:ℂ) := by
    exact_mod_cast (Real.sq_sqrt (show (0:ℝ) ≤ 2/h by positivity))
  rw [phase_sq hh, coordinate_sq]
  unfold phase coordinate
  simp only [map_mul, map_add, conj_ofReal, conj_I]
  push_cast
  generalize (√(2/h) : ℂ) = T at ht ⊢
  field_simp
  ring_nf
  simp only [ht, Complex.I_sq]
  field_simp
  ring

theorem packet_mass {h : ℝ} (hh : 0 < h) :
    ((π:ℂ) / -(-1/(4*(h:ℂ)))) ^ (1/2:ℂ) = (2:ℂ) * (√(π*h):ℂ) := by
  have hmass : (π:ℂ) / -(-1/(4*(h:ℂ))) = ((4*(π*h) : ℝ) : ℂ) := by
    push_cast
    rw [neg_div, neg_neg, one_div, div_inv_eq_mul]
    ring
  rw [hmass, show (1/2:ℂ) = ((1/2:ℝ):ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (show 0 ≤ 4*(π*h) by positivity),
    ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4),
    show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
  push_cast
  rfl

theorem packet_integral {h : ℝ} (hh : 0 < h) (q p : ℝ) (u v : ℂ) :
    (∫ y : ℝ, kernel h q p u v y) =
      (2 * (√(π*h):ℂ) * Complex.exp (-((‖phase h (coordinate q p)‖ ^ 2 / 2 : ℝ) : ℂ)
        + conj (phase h (coordinate q p)) * u)) *
      Complex.exp ((phase h (coordinate q p) - u) * v) := by
  have hb : (-1 / (4*(h:ℂ))).re < 0 := by
    rw [show -1 / (4*(h:ℂ)) = ((-1 / (4*h):ℝ):ℂ) by push_cast; rfl, ofReal_re]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  simp_rw [packet_quad]
  rw [integral_cexp_quadratic hb, packet_exp hh, packet_mass hh, Complex.exp_add]
  ring

#print axioms packet_integral
end Wigner.Fock
