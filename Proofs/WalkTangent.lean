module
public import WalkExpOrder

@[expose] public section

/-!
# A tangent bound for the operator exponential

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof in `walk.tex` (5460dd1c, lines 87-92).
-/

noncomputable section
namespace Wigner.Walk

/-- Apply the scalar tangent inequality on the real spectrum and evaluate
the resulting operator inequality at a unit vector. -/
theorem exp_vector_tangent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) {f : H} (hf : ‖f‖ = 1)
    (x : ℝ) :
    1 + x * (inner ℂ f (A f)).re ≤ (inner ℂ f (NormedSpace.exp (x • A) f)).re := by
  have h : cfc (fun s : ℝ => 1 + x * s) A ≤ cfc (fun s : ℝ => Real.exp (x * s)) A := by
    apply (cfc_le_iff _ _ A (by fun_prop) (by fun_prop) ha).mpr
    intro s _
    rw [add_comm]
    exact Real.add_one_le_exp _
  rw [cfc_const_add 1 (fun s => x * s) A (by fun_prop) ha, map_one,
    cfc_const_mul_id x A ha, cfc_exp_eq_exp_smul ha] at h
  have hb := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right f
  change 0 ≤ (inner ℂ f (NormedSpace.exp (x • A) f - (f + x • A f))).re at hb
  rw [inner_sub_right, inner_add_right, ← Complex.coe_smul x (A f), inner_smul_right,
    Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, sub_nonneg] at hb
  simpa [inner_self_eq_norm_sq_to_K, hf] using hb

#print axioms exp_vector_tangent
end Wigner.Walk
