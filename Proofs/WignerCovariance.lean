module
public import WignerParity

@[expose] public section

/-!
# Physical Wigner covariance under oscillator rotations

Match modulated parity on all Hermite matrix entries. Equality of the
bounded operators follows by applying them to the unconditional L²
expansion. This gives pointwise covariance for arbitrary L² vectors.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

theorem wignerLp_basis {h : ℝ} (hh : 0 < h) (n m : ℕ) (z : ℂ) :
    wignerLp h (hermiteLp hh n) (hermiteLp hh m) z = cross h z n m := by
  rw [wignerLp, wigner_ae h z.re z.im
    (show ⇑(hermiteLp hh n) =ᵐ[volume] hermite h n from (hermite_memLp hh n).coeFn_toLp)
    (show ⇑(hermiteLp hh m) =ᵐ[volume] hermite h m from (hermite_memLp hh m).coeFn_toLp),
    wigner_eq_cross hh, coordinate_re_im]

theorem wignerLp_smul (h : ℝ) (f g : WaveSpace) (z a b : ℂ) :
    wignerLp h (a • f) (b • g) z = a * conj b * wignerLp h f g z := by
  rw [wignerLp_inner, wignerLp_inner, map_smul, inner_smul_left, inner_smul_right]
  ring

theorem wignerLp_swap (h : ℝ) (f g : WaveSpace) (z : ℂ) :
    wignerLp h g f z = conj (wignerLp h f g z) := by
  rw [wignerLp_inner, wignerLp_inner, map_mul, map_inv₀, map_mul,
    Complex.conj_ofReal, Complex.conj_ofReal, inner_conj_symm]
  have ht := (parityIsometry h z.re z.im).inner_map_map f (parityIsometry h z.re z.im g)
  rw [parity_involutive h z.re z.im g] at ht
  rw [ht]

private theorem phase_cancel (t : ℝ) (n m : ℕ) :
    oscillatorPhase t n * conj (oscillatorPhase t m) =
      circleMap 0 1 t ^ m * conj (circleMap 0 1 t) ^ n := by
  rw [oscillatorPhase_factor t n, oscillatorPhase_factor t m, map_mul, map_pow,
    starRingEnd_self_apply]
  have he : oscillatorPhase t 0 * conj (oscillatorPhase t 0) = 1 := by
    rw [Complex.mul_conj', oscillatorPhase_unit]
    simp
  rw [mul_mul_mul_comm, he, one_mul, mul_comm]

theorem rotation_entry {h : ℝ} (hh : 0 < h) (t : ℝ) (z : ℂ) (n m : ℕ) :
    wignerLp h (oscillatorRotation hh t (hermiteLp hh n))
      (oscillatorRotation hh t (hermiteLp hh m)) z =
    wignerLp h (hermiteLp hh n) (hermiteLp hh m) (circleMap 0 1 t*z) := by
  rw [rotation_basis, rotation_basis, wignerLp_smul, wignerLp_basis hh, wignerLp_basis hh,
    cross_rotation h z (show ‖circleMap 0 1 t‖ = 1 by simp), phase_cancel]

private theorem intertwining_basis {h : ℝ} (hh : 0 < h) (t : ℝ) (z : ℂ) (m : ℕ) :
    parityIsometry h z.re z.im (oscillatorRotation hh t (hermiteLp hh m)) =
    oscillatorRotation hh t (parityIsometry h (circleMap 0 1 t*z).re
      (circleMap 0 1 t*z).im (hermiteLp hh m)) := by
  apply (oscillatorRotation hh t).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply]
  apply hermite_ext hh
  intro n
  rw [← LinearIsometryEquiv.inner_map_eq_flip]
  have H := rotation_entry hh t z n m
  rw [wignerLp_inner, wignerLp_inner] at H
  have hne : ((π:ℂ)*h)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr pi_ne_zero) (Complex.ofReal_ne_zero.mpr hh.ne'))
  have H' := congrArg (starRingEnd ℂ) (mul_left_cancel₀ hne H)
  simpa only [inner_conj_symm] using H'

theorem parity_intertwining {h : ℝ} (hh : 0 < h) (t : ℝ) (z : ℂ) (g : WaveSpace) :
    parityIsometry h z.re z.im (oscillatorRotation hh t g) =
    oscillatorRotation hh t (parityIsometry h (circleMap 0 1 t*z).re
      (circleMap 0 1 t*z).im g) := by
  let A := (parityIsometry h z.re z.im).toContinuousLinearMap
  let B := (parityIsometry h (circleMap 0 1 t*z).re
      (circleMap 0 1 t*z).im).toContinuousLinearMap
  let U := (oscillatorRotation hh t).toLinearIsometry.toContinuousLinearMap
  have H := hermite_expansion hh g
  apply ((H.mapL U).mapL A).unique
  apply ((H.mapL B).mapL U).congr_fun
  intro n
  rw [map_smul, map_smul, map_smul, map_smul]
  exact congrArg (fun x : WaveSpace => inner ℂ (hermiteLp hh n) g • x)
    (intertwining_basis hh t z n)

theorem wignerLp_covariance {h : ℝ} (hh : 0 < h) (t : ℝ) (z : ℂ) (f g : WaveSpace) :
    wignerLp h (oscillatorRotation hh t f) (oscillatorRotation hh t g) z =
    wignerLp h f g (circleMap 0 1 t*z) := by
  rw [wignerLp_inner, wignerLp_inner, parity_intertwining hh,
    LinearIsometryEquiv.inner_map_map]

theorem wignerLp_polar {h : ℝ} (hh : 0 < h) (t r φ : ℝ) (f g : WaveSpace) :
    wignerLp h (oscillatorRotation hh t f) (oscillatorRotation hh t g) (circleMap 0 r φ) =
    wignerLp h f g (circleMap 0 r (φ+t)) := by
  rw [wignerLp_covariance hh]
  have he : circleMap 0 1 t * circleMap 0 r φ = circleMap 0 r (φ+t) := by
    simp only [circleMap_zero, Complex.ofReal_add, Complex.ofReal_one, one_mul, add_mul,
      Complex.exp_add]
    ring
  rw [he]

#print axioms wignerLp_basis
#print axioms wignerLp_swap
#print axioms parity_intertwining
#print axioms wignerLp_covariance
#print axioms wignerLp_polar
end Wigner.Fock
