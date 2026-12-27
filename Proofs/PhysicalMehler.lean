module
public import PhysicalCross
public import MehlerSeries

@[expose] public section

/-!
# The two-parameter identity and pointwise angular gain for physical states

All coefficients below are actual one-dimensional Wigner integrals of the
wave functions in HermitePackets.  The vacuum formulas and rotation law use
the same choice of complex coordinate z = q + ip.
-/

noncomputable section
namespace Wigner.Fock

open Real MeasureTheory
open scoped ComplexConjugate

theorem project_rotate {a : ℂ} (ha : ‖a‖ = 1) (f : ℂ → ℂ) (n : ℕ) :
    project n (fun z => f (a*z)) = a ^ n * project n f := by
  have harg : Complex.exp ((a.arg:ℂ) * Complex.I) = a := by
    simpa [ha] using Complex.norm_mul_exp_arg_mul_I a
  have hu (t : ℝ) : circleMap 0 1 (t+a.arg) = a * circleMap 0 1 t := by
    simp [circleMap, add_mul, Complex.exp_add, harg]
    ring
  have hac : a * conj a = 1 := by rw [Complex.mul_conj', ha]; simp
  unfold project
  rw [← smul_eq_mul, ← circleAverage_fun_smul,
    circleAverage_eq_integral_add (f := fun z => a ^ n • (conj z ^ n * f z)) a.arg]
  unfold circleAverage
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [hu, map_mul, mul_pow, smul_eq_mul, ← mul_assoc, ← mul_assoc, ← mul_pow, hac,
    one_pow, one_mul]

theorem cross_rotation (h : ℝ) (z : ℂ) {a : ℂ} (ha : ‖a‖ = 1) (n m : ℕ) :
    cross h (a*z) n m = (a ^ m * conj a ^ n) * cross h z n m := by
  have hac : a * conj a = 1 := by rw [Complex.mul_conj', ha]; simp
  have hphase : phase h (a*z) = a * phase h z := by unfold phase; ring
  have he (u : ℂ) : column (phase h (a*z)) m u =
      a ^ m * column (phase h z) m (conj a * u) := by
    rw [hphase, column, column, norm_mul, ha, one_mul, map_mul,
      show a * phase h z - u = a * (phase h z - conj a * u) by
        rw [mul_sub, ← mul_assoc a (conj a), hac, one_mul], mul_pow,
      show conj a * conj (phase h z) * u = conj (phase h z) * (conj a * u) by ring]
    ring
  unfold cross
  rw [← project_coeff (column_entire _ _), ← project_coeff (column_entire (phase h z) m)]
  rw [show column (phase h (a*z)) m = fun u => a ^ m * column (phase h z) m (conj a*u)
    from funext he, project_mul, project_rotate (show ‖conj a‖ = 1 by simpa using ha)]
  ring

theorem coordinate_re_im (z : ℂ) : coordinate z.re z.im = z := Complex.re_add_im z

/-- The rotation factor on the unit circle is exp(i(m-n)θ). -/
theorem physical_rotation {h : ℝ} (hh : 0 < h) (z : ℂ) {a : ℂ} (ha : ‖a‖ = 1) (n m : ℕ) :
    wigner h (hermite h n) (hermite h m) (a*z).re (a*z).im =
      (a ^ m * conj a ^ n) * wigner h (hermite h n) (hermite h m) z.re z.im := by
  rw [wigner_eq_cross hh, wigner_eq_cross hh, coordinate_re_im, coordinate_re_im,
    cross_rotation h z ha]

theorem cross_vacuum {h : ℝ} (hh : 0 < h) (z : ℂ) (m : ℕ) :
    cross h z 0 m = ((exp (-‖z‖^2/h) / (π*h*√(m.factorial : ℝ)) : ℝ) : ℂ) *
      (phase h z) ^ m := by
  rw [cross, coeff, iteratedDeriv_zero, column, phase_sq hh]
  simp only [Nat.factorial_zero, Nat.cast_one, Real.sqrt_one, div_one, mul_zero, add_zero,
    sub_zero]
  rw [show 2 / h * ‖z‖ ^ 2 / 2 = ‖z‖ ^ 2 / h by ring,
    show -‖z‖ ^ 2 / h = -(‖z‖ ^ 2 / h) by ring,
    Complex.ofReal_div (exp _) _,
    Complex.ofReal_exp, Complex.ofReal_neg]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem physical_vacuum {h : ℝ} (hh : 0 < h) (z : ℂ) (m : ℕ) :
    wigner h (hermite h 0) (hermite h m) z.re z.im =
      ((exp (-‖z‖^2/h) / (π*h*√(m.factorial : ℝ)) : ℝ) : ℂ) * (phase h z) ^ m := by
  rw [wigner_eq_cross hh, coordinate_re_im, cross_vacuum hh]

theorem physical_vacuum_re {h : ℝ} (hh : 0 < h) (z : ℂ) (m : ℕ) :
    (wigner h (hermite h 0) (hermite h m) z.re z.im).re =
      exp (-‖z‖^2/h) / (π*h*√(m.factorial : ℝ)) * ((phase h z) ^ m).re := by
  rw [physical_vacuum hh]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem physical_vacuum_polar {h : ℝ} (hh : 0 < h) (r θ : ℝ) (m : ℕ) :
    (wigner h (hermite h 0) (hermite h m) (r*cos θ) (r*sin θ)).re =
      exp (-r^2/h) / (π*h*√(m.factorial : ℝ)) * ((√(2/h)*r)^m * cos (m*θ)) := by
  let z := coordinate (r*cos θ) (r*sin θ)
  have hr : z.re = r*cos θ := by
    simp only [z, coordinate, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      sub_zero, add_zero, mul_one]
  have hi : z.im = r*sin θ := by
    simp only [z, coordinate, Complex.add_im, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero,
      zero_add, add_zero, mul_one]
  have he : phase h z = ((√(2/h)*r : ℝ) : ℂ) * Complex.exp ((θ:ℂ) * Complex.I) := by
    unfold phase z coordinate
    rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    push_cast
    ring
  have hz : ‖z‖ ^ 2 = r^2 := by
    unfold z
    rw [coordinate_sq, mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  have hp : ((phase h z) ^ m).re = (√(2/h)*r)^m * cos (m*θ) := by
    rw [he, mul_pow, ← Complex.ofReal_pow, ← Complex.exp_natCast_mul, ← mul_assoc,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have H := physical_vacuum_re hh z m
  rw [hr, hi, hp, hz] at H
  exact H

theorem physical_mehler {X Y h : ℝ} (hX : 0 < X) (hY : 0 ≤ Y) (hXY : X*Y < 1)
    (hh : 0 < h) (q p : ℝ) :
    HasSum (fun i : ℕ × ℕ => X ^ i.1 * Y ^ i.2 *
      ‖wigner h (hermite h i.1) (hermite h i.2) q p‖ ^ 2)
      (exp (-(2*(q^2+p^2)/h) * ((1-X)*(1-Y)/(1-X*Y))) / ((π*h)^2 * (1-X*Y))) := by
  simp_rw [wigner_eq_cross hh]
  rw [← coordinate_sq q p]
  exact cross_mehler_series hX hY hXY hh _

theorem physical_angular_gain {V W σ : ℝ} (hV : 0 ≤ V) (hVW : V < W) (hσ : critical < σ) :
    ∃ d δ κ : ℝ, 0 < d ∧ 0 < δ ∧ 0 < κ ∧ 0 < exp (-2*(σ-critical)) ∧
      exp (-2*(σ-critical)) < 1 ∧
      ∀ (n m : ℕ) (h q p : ℝ), n ≤ m → 0 < h → 2*((n:ℝ)*h) ≤ V → W ≤ q^2+p^2 →
      d * ‖wigner h (hermite h n) (hermite h m) q p‖ ^ 2 * exp (-2*σ) ^ (m-n) ≤
        ((π*h)^2)⁻¹ * exp (-2 * (((cost V (n*h) + cost V (m*h))/2 +
          δ + κ*(q^2+p^2 - W)) / h)) * exp (-2*(σ-critical)) ^ (m-n) := by
  obtain ⟨d,δ,κ,hd,hδ,hκ,hq,hq',H⟩ := angular_gain hV hVW hσ
  refine ⟨d,δ,κ,hd,hδ,hκ,hq,hq',?_⟩
  intro n m h q p hnm hh hcut hz
  rw [wigner_eq_cross hh, ← coordinate_sq q p]
  exact H n m h (coordinate q p) hnm hh hcut (by rwa [coordinate_sq])

#print axioms physical_rotation
#print axioms physical_vacuum
#print axioms physical_vacuum_re
#print axioms physical_vacuum_polar
#print axioms physical_mehler
#print axioms physical_angular_gain

end Wigner.Fock
