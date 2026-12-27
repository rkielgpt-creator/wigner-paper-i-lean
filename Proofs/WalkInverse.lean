module
public import WalkPolynomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/-!
# Inverting the odd Taylor test

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 149-151 at bbef314e. For a positive test value we locate
the unique inverse between its logarithm and the value itself.
-/

noncomputable section
namespace Wigner.Walk
open Real Finset

/-- Inverse of the Taylor polynomial of degree `2*m+1`. -/
def taylorInverse (m : ℕ) (y : ℝ) : ℝ := Function.invFun (taylor (2*m+1)) y

theorem taylorInverse_eq (m : ℕ) {y : ℝ} (hy : 0 < y) :
    taylor (2*m+1) (taylorInverse m y) = y := by
  have hlo : taylor (2*m+1) (log y) ≤ y := (odd_le_exp m _).trans_eq (exp_log hy)
  have hhi : y ≤ taylor (2*m+1) y := by
    have h1 : 1 ∈ range (2*m+1+1) := mem_range.mpr (by omega)
    simpa only [taylor, pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
      single_le_sum (f := fun k : ℕ => y^k / (k.factorial : ℝ)) (fun _ _ => by positivity) h1
  have hc : Continuous (taylor (2*m+1)) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_taylor (2*m) x).continuousAt
  have hly := (odd_strictMono m).le_iff_le.mp (hlo.trans hhi)
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc hly hc.continuousOn
    (show y ∈ Set.Icc _ _ from ⟨hlo, hhi⟩)
  exact Function.invFun_eq ⟨x, hx⟩

/-- The logarithmic bound needs no spectral upper bound. -/
theorem certificate_lower {n : ℕ} (hn : 0 < n) {y : ℝ} (hy : 0 < y) :
    log y / n ≤ taylorInverse (n^2) y / n := by
  apply (div_le_div_iff_of_pos_right (show 0 < (n : ℝ) by positivity)).mpr
  apply (log_le_iff_le_exp hy).mpr
  exact (taylorInverse_eq (n^2) hy).symm.trans_le (odd_le_exp _ _)

/-- An upper bound on the certificate is equivalent to the polynomial test. -/
theorem certificate_le_iff {n : ℕ} (hn : 0 < n) {y b : ℝ} (hy : 0 < y) :
    taylorInverse (n^2) y / n ≤ b ↔ y ≤ taylor (2*n^2+1) (n*b) := by
  rw [div_le_iff₀ (show 0 < (n : ℝ) by positivity), mul_comm b,
    ← (odd_strictMono (n^2)).le_iff_le, taylorInverse_eq _ hy]

theorem certificate_bounds {n : ℕ} (hn : 0 < n) {y b : ℝ} (hy : 0 < y)
    (hb : y ≤ taylor (2*n^2+1) (n*b)) :
    log y / n ≤ taylorInverse (n^2) y / n ∧ taylorInverse (n^2) y / n ≤ b :=
  ⟨certificate_lower hn hy, (certificate_le_iff hn hy).mpr hb⟩

#print axioms taylorInverse_eq
#print axioms certificate_lower
#print axioms certificate_le_iff
#print axioms certificate_bounds

end Wigner.Walk
