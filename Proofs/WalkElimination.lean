module
public import WalkTransport
public import OvalAffineCovariance

@[expose] public section

/-!
# Elimination for determinant-one changes of phase coordinates

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 30-42 at 32b38a93.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock

/-- Two quarter turns supply the sign of a negative scale. -/
private theorem implements_squeeze_nonzero (hq : Implements phaseQuarter)
    (hs : ∀ s : ℝ, 0 < s → Implements (phaseSqueeze s)) (s : ℝ) (hne : s ≠ 0) :
    Implements (phaseSqueeze s) := by
  rcases lt_or_gt_of_ne hne with h | h
  · convert (hq.comp hq).comp (hs (-s) (neg_pos.mpr h)) using 1
    funext z
    simp [phaseQuarter, phaseSqueeze]
  · exact hs s h

/-- For a nonzero upper-right entry, use it as the scale between two shears.
If it vanishes, the matrix is already lower triangular. -/
private theorem implements_matrix (hc : ∀ c : ℝ, Implements (phaseChirp c))
    (hq : Implements phaseQuarter) (hs : ∀ s : ℝ, 0 < s → Implements (phaseSqueeze s))
    (a b c d : ℝ) (hd : a*d - b*c = 1) :
    Implements (fun z => ⟨a*z.re + b*z.im, c*z.re + d*z.im⟩) := by
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, sub_zero] at hd
    have ha : a ≠ 0 := left_ne_zero_of_mul_eq_one hd
    convert (hc (c/a)).comp (implements_squeeze_nonzero hq hs a ha) using 1
    funext z
    apply Complex.ext
    · simp [phaseChirp, phaseSqueeze]
    · simp only [Function.comp_apply, phaseChirp, phaseSqueeze, inv_eq_of_mul_eq_one_right hd]
      field_simp
      ring
  · convert (hc (d/b)).comp ((implements_squeeze_nonzero hq hs b hb).comp
      (hq.comp (hc (a/b)))) using 1
    funext z
    apply Complex.ext <;> simp only [Function.comp_apply, phaseChirp, phaseQuarter, phaseSqueeze]
    · field_simp
      ring
    · field_simp
      linear_combination -z.re * hd

/-- The chirps, quarter turn and positive squeezes implement every real
determinant-one linear change of phase coordinates. -/
theorem implements_of_generators (hc : ∀ c : ℝ, Implements (phaseChirp c))
    (hq : Implements phaseQuarter) (hs : ∀ s : ℝ, 0 < s → Implements (phaseSqueeze s))
    (A : ℂ ≃ₗ[ℝ] ℂ) (hd : LinearMap.det A.toLinearMap = 1) : Implements A := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two] at hd
  simp [LinearMap.toMatrix_apply] at hd
  convert implements_matrix hc hq hs (A 1).re (A Complex.I).re (A 1).im (A Complex.I).im hd using 1
  funext z
  have hz : z.re • (1 : ℂ) + z.im • Complex.I = z := by simp [Complex.real_smul]
  conv_lhs => rw [← hz, map_add, map_smul, map_smul]
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.smul_re,
    Complex.smul_im, smul_eq_mul] <;> ring

#print axioms implements_of_generators
end Wigner.Walk
