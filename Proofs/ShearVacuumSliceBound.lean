module
public import ShearVacuumBilinear
@[expose] public section
/-! Reduction to odd pieces, without assuming estimates for the even
Cauchy integrals. The decay in the outer variable is integrated here. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal
open scoped Real
variable {d : ℕ} {ε w q B : ℝ} {X Y : Leg} {flip : Bool}

def LineEstimate (d : ℕ) (ε : ℝ) (flip : Bool) (X Y : Leg) :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ R, 1 ≤ R → ∀ n j x, X R n j x ≠ 0 →
    ∀ F G : PhysicalH d, IsSchwartzWave F → IsSchwartzWave G →
    ‖sliceForm flip ε F G (Y R n j) x‖ ≤ A * decay d x * ‖G‖ * ‖F‖

theorem line_even (d : ℕ) (X : Leg) (flip : Bool) (hw : 0 < w) (hs : (2+ε^2)*w ≤ 1) :
    LineEstimate d ε flip X (evenLeg w) := by
  refine ⟨1,zero_le_one,fun R hR n j x _ F G hF hG => ?_⟩
  rw [one_mul]
  exact slice_even flip hw hs hR n j x hF hG

theorem integrated_line (cost : LegCost d X B) (hY : regularLeg Y)
    (h : LineEstimate d ε flip X Y) :
    if flip then finiteControl d ε Y X else finiteControl d ε X Y := by
  obtain ⟨A,hA,h⟩ := h
  have aux (R : ℝ) (hR : 1 ≤ R) (n j : ℕ) (F G : PhysicalH d)
      (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
      ‖oriented flip ε F G (X R n j) (Y R n j)‖ ≤ B*A*‖G‖*‖F‖ := by
    have hf := cost.regular R hR n j
    rw [oriented_iterated flip ε hF hG hf (hY R hR n j)]
    have hi : Integrable (fun x => ‖X R n j x‖ * decay d x) volume := by
      have hc : Continuous (decay d) := by unfold decay; fun_prop (disch:=intro x; positivity)
      apply (hf.norm.mul_const (2^d : ℝ)).mono' (hf.norm.aestronglyMeasurable.mul hc.aestronglyMeasurable)
      filter_upwards with x
      change ‖‖X R n j x‖ * decay d x‖ ≤ _
      rw [Real.norm_of_nonneg (by unfold decay; positivity)]
      exact mul_le_mul_of_nonneg_left (decay_uniform d x) (norm_nonneg _)
    let C := A*‖G‖*‖F‖
    have hc : 0 ≤ C := by unfold C; positivity
    refine (norm_integral_le_of_norm_le (hi.mul_const C) ?_).trans ?_
    · filter_upwards with x
      rw [norm_mul]
      by_cases hx : X R n j x = 0
      · rw [hx,norm_zero,zero_mul,zero_mul,zero_mul]
      apply le_trans (mul_le_mul_of_nonneg_left (h R hR n j x hx F G hF hG) (norm_nonneg _))
      exact le_of_eq (by unfold C; ring)
    · rw [integral_mul_const]
      exact (mul_le_mul_of_nonneg_right (cost.bound R hR n j) hc).trans_eq (by unfold C; ring)
  have hn := mul_nonneg cost.nonneg hA
  cases flip
  · exact ⟨B*A,hn,aux⟩
  · exact ⟨B*A,hn,aux⟩

theorem combine_right (hX : regularLeg X) (hw : 0 < w)
    (he : finiteControl d ε X (evenLeg w)) (ho : finiteControl d ε X (oddLeg w)) :
    finiteControl d ε X (inside w) := by
  obtain ⟨A,hA,h⟩ := he
  obtain ⟨B,hB,k⟩ := ho
  refine ⟨A+B,by positivity,fun R hR n j F G hF hG => ?_⟩
  rw [inside_add,pairing_add_right ε hF hG (hX R hR n j)
    (evenLeg_regular w R hR n j) (oddLeg_regular hw R hR n j),add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h R hR n j F G hF hG) (k R hR n j F G hF hG))

theorem combine_left (hY : regularLeg Y) (hw : 0 < w)
    (he : finiteControl d ε (evenLeg w) Y) (ho : finiteControl d ε (oddLeg w) Y) :
    finiteControl d ε (inside w) Y := by
  obtain ⟨A,hA,h⟩ := he
  obtain ⟨B,hB,k⟩ := ho
  refine ⟨A+B,by positivity,fun R hR n j F G hF hG => ?_⟩
  rw [inside_add,pairing_add_left ε hF hG (evenLeg_regular w R hR n j)
    (oddLeg_regular hw R hR n j) (hY R hR n j),add_mul,add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h R hR n j F G hF hG) (k R hR n j F G hF hG))

#print axioms integrated_line
end Flandrin.InverseCutoff
