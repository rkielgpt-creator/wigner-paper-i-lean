module
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Tactic

@[expose] public section

/-!
Theorem 5.1. Convert the existing estimates in Euclidean unit directions
to the actual global operator norms of the first and second derivatives.
The Hessian is the curried second Fréchet derivative throughout.
-/
noncomputable section
namespace Flandrin

open scoped ContDiff InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem line_deriv_eq {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v : E) (t : ℝ) :
    deriv (fun s : ℝ => f (x + s • v)) t = fderiv ℝ f (x+t • v) v := by
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v t := by
    simpa using ((hasDerivAt_id' t).smul_const v).const_add x
  exact (((hf.differentiable (by simp)) (x+t • v)).hasFDerivAt.comp_hasDerivAt t hl).deriv

set_option maxHeartbeats 1000000 in
theorem line_second_eq {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x v : E) :
    iteratedDeriv 2 (fun s : ℝ => f (x + s • v)) 0 =
      fderiv ℝ (fderiv ℝ f) x v v := by
  rw [show 2 = 1+1 by decide, iteratedDeriv_succ, iteratedDeriv_one,
    funext (line_deriv_eq hf x v)]
  have hl : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hh := ((hd.differentiable (by norm_num)) (x+(0:ℝ) • v)).hasFDerivAt.comp_hasDerivAt 0 hl
  simpa [Function.comp_def] using (hh.clm_apply (hasDerivAt_const (0:ℝ) v)).deriv

private theorem norm_scale_diag (B : E →L[ℝ] E →L[ℝ] ℝ) (v : E) (hv : v ≠ 0) :
    B v v = ‖v‖ ^ 2 * B (‖v‖⁻¹ • v) (‖v‖⁻¹ • v) := by
  have h : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  rw [map_smul B]
  change B v v = ‖v‖^2 * (‖v‖⁻¹ * B v (‖v‖⁻¹ • v))
  rw [map_smul, smul_eq_mul]
  field_simp

theorem hessian_lower_of_unit (B : E →L[ℝ] E →L[ℝ] ℝ)
    (h : ∀ v : E, ‖v‖ = 1 → 1 ≤ B v v) (v : E) : ‖v‖ ^ 2 ≤ B v v := by
  by_cases hv : v = 0
  · simp [hv]
  rw [norm_scale_diag B v hv]
  exact le_mul_of_one_le_right (sq_nonneg _) (h _ (NormedSpace.norm_normalize hv))

/-- Polarization and the parallelogram identity preserve the constant. -/
theorem symmetric_bilinear_bound (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hs : ∀ v w, B v w = B w v) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ v : E, ‖v‖ = 1 → |B v v| ≤ δ) : ‖B‖ ≤ δ := by
  have hb (v : E) : |B v v| ≤ ‖v‖ ^ 2 * δ := by
    by_cases hv : v = 0
    · simp [hv]
    rw [norm_scale_diag B v hv, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left (h _ (NormedSpace.norm_normalize hv)) (sq_nonneg _)
  refine ContinuousLinearMap.opNorm_le_of_unit_norm hδ fun v hv =>
    ContinuousLinearMap.opNorm_le_of_unit_norm hδ fun w hw => ?_
  have he : 4 * B v w = B (v+w) (v+w) - B (v-w) (v-w) := by
    rw [map_add B, map_sub B]
    change 4 * B v w = (B v (v+w) + B w (v+w)) - (B v (v-w) - B w (v-w))
    rw [map_add, map_add, map_sub, map_sub, hs w v]
    ring
  have hn : ‖v+w‖^2 + ‖v-w‖^2 = 4 := by
    rw [sq, sq, parallelogram_law_with_norm_mul ℝ, hv, hw]
    norm_num
  have hh := (abs_sub (B (v+w) (v+w)) (B (v-w) (v-w))).trans
    (add_le_add (hb (v+w)) (hb (v-w)))
  rw [← he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4), ← add_mul, hn] at hh
  rw [Real.norm_eq_abs]
  linarith

/-- A single uniform majorant smaller than the prescribed tolerance
controls the supremum of each norm on the entire space. -/
theorem uniform_jet_bound {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    {δ ε : ℝ} (hδ : 0 ≤ δ) (hδε : δ < ε)
    (h₀ : ∀ x, |f x| ≤ δ)
    (h₁ : ∀ x v : E, ‖v‖ = 1 → |deriv (fun s : ℝ => f (x+s • v)) 0| ≤ δ)
    (h₂ : ∀ x v : E, ‖v‖ = 1 → |iteratedDeriv 2 (fun s : ℝ => f (x+s • v)) 0| ≤ δ) :
    max (⨆ x, |f x|) (max (⨆ x, ‖fderiv ℝ f x‖)
      (⨆ x, ‖fderiv ℝ (fderiv ℝ f) x‖)) < ε := by
  refine lt_of_le_of_lt (max_le (ciSup_le h₀) (max_le (ciSup_le ?_) (ciSup_le ?_))) hδε
  · intro x
    refine ContinuousLinearMap.opNorm_le_of_unit_norm hδ fun v hv => ?_
    simpa [line_deriv_eq hf, Real.norm_eq_abs] using h₁ x v hv
  · intro x
    refine symmetric_bilinear_bound _ (hf.contDiffAt.isSymmSndFDerivAt (by simp)) hδ ?_
    intro v hv
    simpa only [line_second_eq hf] using h₂ x v hv

/-- The upper edge concerns the positive side of the spectrum. -/
theorem spectrum_upper_of_rayleigh {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (A : H →L[ℂ] H) (ha : IsSelfAdjoint A)
    (u : H) (hu : ‖u‖ = 1) {M : ℝ} (h : M < (⟪u, A u⟫_ℂ).re) :
    M < sSup (spectrum ℝ A) := by
  have hb : A ≤ algebraMap ℝ (H →L[ℂ] H) (sSup (spectrum ℝ A)) :=
    (le_algebraMap_iff_spectrum_le ha).mpr
      (fun _ hx => le_csSup (spectrum.isCompact ℝ A).bddAbove hx)
  have hp := (ContinuousLinearMap.le_def.mp hb).re_inner_nonneg_right u
  change 0 ≤ (⟪u, sSup (spectrum ℝ A) • u - A u⟫_ℂ).re at hp
  rw [inner_sub_right, ← Complex.coe_smul, inner_smul_right, inner_self_eq_norm_sq_to_K, hu] at hp
  exact h.trans_le (by simpa [sub_nonneg] using hp)

#print axioms uniform_jet_bound
#print axioms hessian_lower_of_unit
#print axioms spectrum_upper_of_rayleigh

end Flandrin
