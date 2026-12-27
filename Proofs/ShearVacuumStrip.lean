module
public import ShearVacuumUndamped
@[expose] public section
/-! Uniform undamped decay on the complete two strips, directly from
the physical damped Gaussian norm, including the central square. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount
open scoped Real
variable {d : ℕ} {ε x y : ℝ} {F G : PhysicalH d}

theorem strip_gap (h : |(2+ε^2)*y| ≤ 1) :
    ((1+|x|)/2)^2 ≤ 1 + paperB ε * (x+y)^2 - (ε*(x-y))^2/4 := by
  have he : 1 + paperB ε * (x+y)^2 - (ε*(x-y))^2/4 =
      1+x^2+y^2+x*((2+ε^2)*y) := by unfold paperB; ring
  rw [he]
  have hl : -|x| ≤ x*((2+ε^2)*y) :=
    (abs_le.mp (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) h)).1
  nlinarith [sq_nonneg (|x|-1),sq_abs x,sq_nonneg y]

theorem determinant_decay {z x : ℝ} (h : ((1+|x|)/2)^2 ≤ z) (d : ℕ) :
    z^(-(d:ℝ)/2) ≤ (2/(1+|x|))^d := by
  have hp : 0 < (1+|x|)/2 := by positivity
  apply le_trans (Real.rpow_le_rpow_of_nonpos (pow_pos hp 2) h
    (show -(d:ℝ)/2 ≤ 0 by rw [neg_div]; exact neg_nonpos.mpr (by positivity)))
  rw [← Real.rpow_natCast_mul hp.le, Nat.cast_ofNat,show 2*(-(d:ℝ)/2) = -(d:ℝ) by ring,
    Real.rpow_neg hp.le,Real.rpow_natCast,← inv_pow,inv_div]

theorem strip_x (h : |(2+ε^2)*(2*π*y)| ≤ 1)
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    ‖undampedForm ε (x,y) F G‖ ≤ (2/(1+|2*π*x|))^d * ‖G‖ * ‖F‖ := by
  have he := strip_gap (x:=2*π*x) h
  have hp := lt_of_lt_of_le (by positivity) he
  unfold undampedForm
  rw [angularChange_apply]
  dsimp only
  rw [mul_add,mul_right_comm (2*π) ε (x-y),mul_sub,mul_comm _ ε]
  exact (undamped_norm (paperB_pos ε) hp hF hG).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (determinant_decay he d) (norm_nonneg _)) (norm_nonneg _))

theorem strip_y (h : |(2+ε^2)*(2*π*x)| ≤ 1)
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    ‖undampedForm ε (x,y) F G‖ ≤ (2/(1+|2*π*y|))^d * ‖G‖ * ‖F‖ := by
  have he := strip_gap (x:=2*π*y) h
  rw [add_comm (2*π*y),mul_pow ε,sub_sq_comm (2*π*y),← mul_pow] at he
  have hp := lt_of_lt_of_le (by positivity) he
  unfold undampedForm
  rw [angularChange_apply]
  dsimp only
  rw [mul_add,mul_right_comm (2*π) ε (x-y),mul_sub,mul_comm _ ε]
  exact (undamped_norm (paperB_pos ε) hp hF hG).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (determinant_decay he d) (norm_nonneg _)) (norm_nonneg _))

#print axioms strip_x
#print axioms strip_y
end Flandrin.InverseCutoff
