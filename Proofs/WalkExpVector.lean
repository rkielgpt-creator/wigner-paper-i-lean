module
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Vector expectations of the operator exponential

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof in `walk.tex` (5460dd1c, lines 87-92). We pass the norm
convergent series through evaluation at the vector, the inner product
and the real part.
-/

noncomputable section
namespace Wigner.Walk

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The exponential series evaluated on the same vector in both slots. -/
theorem exp_vector_series [CompleteSpace H] (A : H →L[ℂ] H) (f : H) (x : ℝ) :
    HasSum (fun k : ℕ => (x ^ k / k.factorial) * (inner ℂ f ((A ^ k) f)).re)
      (inner ℂ f (NormedSpace.exp (x • A) f)).re := by
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (x • A)
  have hv := hs.mapL (ContinuousLinearMap.apply ℂ H f)
  have hr := (hv.mapL (innerSL ℂ f)).mapL Complex.reCLM
  refine hr.congr_fun fun k => ?_
  rw [Complex.reCLM_apply, innerSL_apply_apply, ContinuousLinearMap.apply_apply,
    smul_pow, smul_smul, inv_mul_eq_div]
  change _ = (inner ℂ f ((x ^ k / k.factorial) • (A ^ k) f)).re
  rw [← Complex.coe_smul, inner_smul_right, Complex.re_ofReal_mul]

/-- On unit vectors the absolute terms are bounded by the scalar exponential
series at `x * R` whenever `R` bounds the operator norm. -/
theorem exp_vector_bound {A : H →L[ℂ] H} {f : H} {x R : ℝ}
    (hx : 0 ≤ x) (hf : ‖f‖ = 1) (hA : ‖A‖ ≤ R) (k : ℕ) :
    ‖(x ^ k / k.factorial) * (inner ℂ f ((A ^ k) f)).re‖ ≤ (x * R) ^ k / k.factorial := by
  have hp : ‖(A ^ k) f‖ ≤ R ^ k := by
    induction k with
    | zero => simp [hf]
    | succ k ih =>
      rw [pow_succ', pow_succ']
      exact A.le_of_opNorm_le_of_le hA ih
  have hc : 0 ≤ x ^ k / (k.factorial : ℝ) := div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)
  rw [norm_mul, Real.norm_of_nonneg hc, Real.norm_eq_abs, mul_pow, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans
    ((norm_inner_le_norm _ _).trans ?_)) hc
  rwa [hf, one_mul]

#print axioms exp_vector_series
#print axioms exp_vector_bound

end Wigner.Walk
