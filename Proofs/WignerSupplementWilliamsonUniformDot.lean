module
public import Mathlib.Analysis.InnerProductSpace.Rayleigh

@[expose] public section

/-! Uniform Williamson frequency and frame bounds in the actual
Euclidean norm from cI≤Q≤CI, using the symplectic paired equations.
The author's positive Q-metric frame has rate r with frequency 1/r.
No lower-bound on a chosen arbitrary eigenbasis condition number is
assumed. The norm sandwich is proved for both the frame and its inverse. -/

open scoped InnerProductSpace

namespace Wigner.SupplementPV

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Operator norm sandwich proved from the literal positive quadratic
form. The Rayleigh formula is Mathlib's standard symmetric-operator
theorem, not a supplied matrix norm assumption. -/
theorem symmetric_quadratic_norm_sandwich_dot (Q : E→L[ℝ] E)
    (hQ : Q.IsSymmetric) (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hq : ∀ x:E, c*‖x‖^2 ≤ ⟪Q x,x⟫_ℝ ∧ ⟪Q x,x⟫_ℝ ≤ C*‖x‖^2) :
    ∀ x:E, c*‖x‖ ≤ ‖Q x‖ ∧ ‖Q x‖ ≤ C*‖x‖ := by
  have hC : 0 ≤ C := hc.le.trans hcC
  have hnorm : ‖Q‖ ≤ C := by
    rw [Q.norm_eq_iSup_rayleighQuotient hQ]
    apply ciSup_le
    intro x
    by_cases hx : x=0
    · subst x
      simpa [ContinuousLinearMap.rayleighQuotient] using hC
    · have hxp : 0 < ‖x‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
      have hq₀ : 0 ≤ ⟪Q x,x⟫_ℝ := (mul_nonneg hc.le (sq_nonneg _)).trans (hq x).1
      change |⟪Q x,x⟫_ℝ/‖x‖^2| ≤ C
      rw [abs_of_nonneg (div_nonneg hq₀ hxp.le)]
      exact (div_le_iff₀ hxp).mpr (hq x).2
  intro x
  constructor
  · by_cases hx : ‖x‖ = 0
    · simp [hx]
    · have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
      apply le_of_mul_le_mul_right _ hp
      have h := (hq x).1.trans (real_inner_le_norm (Q x) x)
      nlinarith only [h]
  · exact (Q.le_opNorm x).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))

/-- The exact paired eigen-equations Jq=rQp, Jp=-rQq imply c≤1/r≤C.
These are the equations of the author's Q⁻¹J metric-Hamiltonian
construction, with its inverse-rate convention made explicit. -/
theorem williamson_paired_frequency_bounds_dot (Q : E→L[ℝ] E)
    (J : E→ₗᵢ[ℝ] E) (q p : E) (r c C : ℝ)
    (hr : 0 < r) (hq₀ : q ≠ 0)
    (hQ : ∀ x:E, c*‖x‖ ≤ ‖Q x‖ ∧ ‖Q x‖ ≤ C*‖x‖)
    (hJq : J q = r • Q p) (hJp : J p = (-r) • Q q) :
    c ≤ r⁻¹ ∧ r⁻¹ ≤ C := by
  have hq : ‖q‖=r*‖Q p‖ := by
    calc
      _ = ‖J q‖ := (J.norm_map q).symm
      _ = _ := by rw [hJq,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
  have hp : ‖p‖=r*‖Q q‖ := by
    calc
      _ = ‖J p‖ := (J.norm_map p).symm
      _ = _ := by rw [hJp,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hr]
  have h₁ : ‖q‖ ≤ r*C*‖p‖ := by
    rw [hq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ p).2 hr.le
  have h₂ : ‖p‖ ≤ r*C*‖q‖ := by
    rw [hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ q).2 hr.le
  have h₃ : r*c*‖p‖ ≤ ‖q‖ := by
    rw [hq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ p).1 hr.le
  have h₄ : r*c*‖q‖ ≤ ‖p‖ := by
    rw [hp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ q).1 hr.le
  have hpos : 0 < ‖q‖+‖p‖ := add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hq₀) (norm_nonneg _)
  have hlow : r*c ≤ 1 := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [h₃,h₄]
  have hup : 1 ≤ r*C := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [h₁,h₂]
  constructor
  · rw [← one_div]
    apply (le_div_iff₀ hr).mpr
    simpa only [mul_comm c r] using hlow
  · rw [← one_div]
    exact (div_le_iff₀ hr).mpr (by simpa only [mul_comm C r] using hup)

/-- Actual uniform frame and inverse norm from the congruence equality.
Q and R have the same c,C form bounds; R is the diagonal frequency
matrix. This yields √(C/c) for both maps without a dimension factor. -/
theorem williamson_frame_uniform_norm_dot (Q R : E→L[ℝ] E)
    (M : E≃L[ℝ] E) (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hQ : ∀ x:E, c*‖x‖^2 ≤ ⟪Q x,x⟫_ℝ ∧ ⟪Q x,x⟫_ℝ ≤ C*‖x‖^2)
    (hR : ∀ x:E, c*‖x‖^2 ≤ ⟪R x,x⟫_ℝ ∧ ⟪R x,x⟫_ℝ ≤ C*‖x‖^2)
    (hcong : ∀ x:E, ⟪Q (M x),M x⟫_ℝ = ⟪R x,x⟫_ℝ) :
    ‖(M:E→L[ℝ]E)‖ ≤ √(C/c) ∧ ‖(M.symm:E→L[ℝ]E)‖ ≤ √(C/c) := by
  have hs : 0 ≤ C/c := div_nonneg (hc.le.trans hcC) hc.le
  have h₁ (x:E) : ‖M x‖^2 ≤ (C/c)*‖x‖^2 := by
    have h := (hQ (M x)).1
    rw [hcong x] at h
    have h := h.trans (hR x).2
    have hz : ‖M x‖^2 ≤ C*‖x‖^2/c := (le_div_iff₀ hc).mpr (by nlinarith only [h])
    convert hz using 1
    ring
  have h₂ (x:E) : ‖M.symm x‖^2 ≤ (C/c)*‖x‖^2 := by
    have h := (hR (M.symm x)).1
    rw [← hcong,ContinuousLinearEquiv.apply_symm_apply] at h
    have hz := h.trans (hQ x).2
    have hz' : ‖M.symm x‖^2 ≤ C*‖x‖^2/c := (le_div_iff₀ hc).mpr (by nlinarith only [hz])
    convert hz' using 1
    ring
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖M x‖ ≤ √(C/c)*‖x‖
    have ht := Real.le_sqrt_of_sq_le (h₁ x)
    rw [Real.sqrt_mul hs,Real.sqrt_sq (norm_nonneg x)] at ht
    exact ht
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    change ‖M.symm x‖ ≤ √(C/c)*‖x‖
    have ht := Real.le_sqrt_of_sq_le (h₂ x)
    rw [Real.sqrt_mul hs,Real.sqrt_sq (norm_nonneg x)] at ht
    exact ht

#print axioms symmetric_quadratic_norm_sandwich_dot
#print axioms williamson_paired_frequency_bounds_dot
#print axioms williamson_frame_uniform_norm_dot

end Wigner.SupplementPV

