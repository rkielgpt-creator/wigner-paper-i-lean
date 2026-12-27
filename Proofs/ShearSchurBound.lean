module
public import ShearSchurRow

@[expose] public section

/-! # The Schur inequality for square-integrable vectors -/
noncomputable section
namespace Flandrin.ShearSchur
open MeasureTheory
open scoped ComplexConjugate ComplexInnerProductSpace

variable {K : ℝ → ℝ → ℂ} {L : ℝ} {d : ℕ}

theorem Datum.action_sq_le (h : Datum K L) (F : PhysicalH d) :
    ‖h.action F‖^2 ≤ L^d * ‖F‖^2 := by
  obtain ⟨w,hw⟩ := h.tensor_weight d
  let M := fun p : Xspace d × Xspace d => (row K w F p + row K w F p.swap)/2
  have hr := hw.row_integrable h F
  have hm : Integrable M (volume.prod volume) := (hr.add hr.swap).div_const _
  have hsq := congrArg norm (h.action_sq F)
  rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hsq
  rw [hsq]
  refine (norm_integral_le_of_norm_le hm.integral_prod_left ?_).trans_eq ?_
  · filter_upwards [hm.prod_right_ae] with y hy
    exact norm_integral_le_of_norm_le hy
      (Filter.Eventually.of_forall fun z => hw.pointwise F y z)
  · rw [←integral_prod M hm]
    unfold M
    have hs : Integrable (fun p : Xspace d × Xspace d => row K w F p.swap) (volume.prod volume) := hr.swap
    rw [integral_div,integral_add hr hs,integral_prod_swap,hw.row_total h F]
    ring

theorem half_exponent (hL : 0 < L) (d : ℕ) :
    (L ^ ((d:ℝ)/2))^2 = L^d := by
  rw [← Real.rpow_mul_natCast hL.le,show (d:ℝ)/2 * (↑(2:ℕ):ℝ) = d by push_cast;ring,
    Real.rpow_natCast]

theorem Datum.action_bound (h : Datum K L) (F : PhysicalH d) :
    ‖h.action F‖ ≤ L ^ ((d:ℝ)/2) * ‖F‖ := by
  have := h.pos
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ (0:ℕ))).mp
  rw [mul_pow,half_exponent h.pos]
  exact h.action_sq_le F

theorem Datum.pair_bound (h : Datum K L) (F G : PhysicalH d) :
    ‖∫ x, ∫ y, conj (G x) * tensor d K x y * F y‖ ≤
      L ^ ((d:ℝ)/2) * (‖G‖ * ‖F‖) := by
  rw [←h.action_inner F G,mul_left_comm]
  exact (norm_inner_le_norm G (h.action F)).trans
    (mul_le_mul_of_nonneg_left (h.action_bound F) (norm_nonneg _))

#print axioms Datum.pair_bound
end Flandrin.ShearSchur
