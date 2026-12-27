module
public import WalkWeylDefs
public import WignerCovariance

@[expose] public section

/-!
# Parity and displacement of the physical Hermite vacuum

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team following the bounded
planar team's walk.tex 67-68 at cb87dfbe. We use Account 5's L² parity
pairing (WignerParity), Hermite matrix entries (WignerCovariance), vacuum
formula (PhysicalMehler), and normalization (HermiteOrthonormal).
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Real

/-- The vacuum expectation of the parity centered at `a`. -/
theorem vacuum_parity_inner {h : ℝ} (hh : 0 < h) (a : ℂ) :
    inner ℂ (parity h a (hermiteLp hh 0)) (hermiteLp hh 0) =
      (Real.exp (-‖a‖^2/h) : ℂ) := by
  have e := wignerLp_basis hh 0 0 a
  rw [wignerLp_inner, cross_vacuum hh, Nat.factorial_zero, Nat.cast_one, Real.sqrt_one,
    mul_one, pow_zero, mul_one, Complex.ofReal_div, Complex.ofReal_mul, div_eq_inv_mul] at e
  exact mul_left_cancel₀ (inv_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr pi_ne_zero)
    (Complex.ofReal_ne_zero.mpr hh.ne'))) e

/-- At the origin the unit vectors have inner product one. -/
theorem vacuum_parity {h : ℝ} (hh : 0 < h) :
    parity h 0 (hermiteLp hh 0) = hermiteLp hh 0 := by
  apply eq_of_norm_sub_eq_zero
  apply sq_eq_zero_iff.mp
  rw [norm_sub_sq (𝕜 := ℂ), LinearIsometry.norm_map, (hermiteLp_orthonormal hh).norm_eq_one,
    vacuum_parity_inner hh]
  norm_num

/-- The displacement by `2 * a` in the walk gives the Gaussian at `a`. -/
theorem vacuum_overlap {h : ℝ} (hh : 0 < h) (a : ℂ) :
    inner ℂ (hermiteLp hh 0) (disp h (2*a) (hermiteLp hh 0)) =
      (Real.exp (-‖a‖^2/h) : ℂ) := by
  change inner ℂ (hermiteLp hh 0) (parity h (2*a/2) (parity h 0 (hermiteLp hh 0))) = _
  rw [mul_div_cancel_left₀ a (by norm_num : (2:ℂ) ≠ 0), vacuum_parity hh,
    ← inner_conj_symm, vacuum_parity_inner hh, Complex.conj_ofReal]

#print axioms vacuum_parity_inner
#print axioms vacuum_parity
#print axioms vacuum_overlap
end Wigner.Walk
