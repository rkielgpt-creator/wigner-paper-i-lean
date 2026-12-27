module
public import WalkFunctional
public import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

/-!
# Spectral bounds for the operator exponential

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof in `walk.tex` (5460dd1c, lines 82-92 and 119-121). We relate
the real functional calculus to the power series by commuting the
exponential with evaluation and the spectral homomorphism.
-/

noncomputable section
namespace Wigner.Walk

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped ContinuousFunctionalCalculus in
/-- The spectral exponential is the exponential of the scaled operator. -/
theorem cfc_exp_eq_exp_smul {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) (x : ℝ) :
    cfc (fun s : ℝ => Real.exp (x * s)) A = NormedSpace.exp (x • A) := by
  let g : C(spectrum ℝ A, ℝ) := ⟨fun s => x * s.val, by fun_prop⟩
  have hg : cfcHom ha g = x • A := by
    rw [← cfc_const_mul_id x A ha, cfc_apply _ _ ha]
    rfl
  let _ : Algebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℝ (H →L[ℂ] H)
  rw [← hg, ← NormedSpace.map_exp _ (cfcHom_continuous ha), cfc_apply _ _ ha]
  congr 1
  ext s
  change Real.exp (g s) = _
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.map_exp (ContinuousMap.evalAlgHom ℝ ℝ s)
    (continuous_eval_const s) g).symm

/-- A cutoff supported above `r` gives a lower bound for every vector. -/
theorem exp_cutoff_lower {A : H →L[ℂ] H} (ha : IsSelfAdjoint A) {ψ : ℝ → ℝ}
    (hp : Continuous ψ) (hle : ∀ s, ψ s ≤ 1) {r : ℝ} (hs : tsupport ψ ⊆ Set.Ioi r)
    {x : ℝ} (hx : 0 ≤ x) (f : H) :
    Real.exp (x * r) * (inner ℂ f (cfc ψ A f)).re ≤
      (inner ℂ f (cfc (fun s : ℝ => Real.exp (x * s)) A f)).re := by
  have h : cfc (fun s => Real.exp (x * r) * ψ s) A ≤
      cfc (fun s : ℝ => Real.exp (x * s)) A := by
    apply (cfc_le_iff (fun s => Real.exp (x * r) * ψ s) _ _
      (continuous_const.mul hp).continuousOn (by fun_prop) ha).mpr
    intro s _
    by_cases hz : ψ s = 0
    · rw [hz, mul_zero]
      exact Real.exp_nonneg _
    have hrs : r < s := hs (subset_tsupport ψ hz)
    exact (mul_le_of_le_one_right (Real.exp_nonneg _) (hle s)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrs.le hx))
  rw [cfc_const_mul _ ψ A hp.continuousOn] at h
  have hb := (ContinuousLinearMap.le_def.mp h).re_inner_nonneg_right f
  change 0 ≤ (inner ℂ f
    (cfc (fun s : ℝ => Real.exp (x * s)) A f - Real.exp (x * r) • cfc ψ A f)).re at hb
  rwa [inner_sub_right, ← Complex.coe_smul, inner_smul_right,
    Complex.sub_re, Complex.re_ofReal_mul, sub_nonneg] at hb

/-- A spectral upper bound controls the absolute value of each real
unit-vector expectation, including when the spectrum contains negative values. -/
theorem exp_cutoff_upper {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    {b : ℝ} (hb : ∀ s ∈ spectrum ℝ A, s ≤ b) {x : ℝ} (hx : 0 ≤ x)
    {f : H} (hf : ‖f‖ = 1) :
    ‖(inner ℂ f (cfc (fun s : ℝ => Real.exp (x * s)) A f)).re‖ ≤ Real.exp (x * b) := by
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [hf, one_mul]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  rw [hf, mul_one]
  apply (norm_cfc_le_iff _ A (Real.exp_nonneg _) (by fun_prop) ha).mpr
  intro s hs
  rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hb s hs) hx)

#print axioms cfc_exp_eq_exp_smul
#print axioms exp_cutoff_lower
#print axioms exp_cutoff_upper

end Wigner.Walk
