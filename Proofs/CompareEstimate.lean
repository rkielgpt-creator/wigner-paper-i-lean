module
public import CompareMixed
public import CompareBounds

@[expose] public section

/-! Exact comparison logarithm on a small square. We give the
representative value zero on both full coordinate axes, including
outside the neighborhood where the logarithm is used. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace Metric
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ}

def comparisonLog (P Q : Mat d) (x y : ℝ) :=
  if x = 0 ∨ y = 0 then 0 else relativeLog P Q x y

theorem comparisonLog_eq (P Q : Mat d) :
    Function.uncurry (comparisonLog P Q) =ᶠ[𝓝 0] Function.uncurry (relativeLog P Q) := by
  have hx : Tendsto Prod.fst (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_fst.tendsto 0
  have hy : Tendsto Prod.snd (𝓝 (0:ℝ × ℝ)) (𝓝 (0:ℝ)) := continuous_snd.tendsto 0
  filter_upwards [hx.eventually (relativeLog_axis P Q),hy.eventually (relativeLog_axis P Q)]
    with p ha hb
  rcases p with ⟨x,y⟩
  change comparisonLog P Q x y = relativeLog P Q x y
  unfold comparisonLog
  split
  · next h =>
      rcases h with rfl|rfl
      · exact hb.2.symm
      · exact ha.1.symm
  · rfl

theorem comparisonLog_mixed (P Q : Mat d) :
    deriv (fun y => deriv (fun x => comparisonLog P Q x y) 0) 0 = 0 := by
  rw [←relativeLog_mixed P Q]
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff.mp (comparisonLog_eq P Q)
  apply EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with y hy
  apply EventuallyEq.deriv_eq
  filter_upwards [ball_mem_nhds (0:ℝ) hr] with x hx
  apply he (y := (x,y))
  simpa [dist_zero_right,Prod.norm_def] using
    And.intro (mem_ball.mp hx) (mem_ball.mp hy)

theorem comparisonLog_data (P Q : Mat d) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ (∀ s : ℝ, s ≤ r →
      Nonempty (MixedLog (comparisonLog P Q) s C)) ∧
      ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
        comparisonLog P Q x y = relativeLog P Q x y ∧
        comparisonC P Q x y * exp (comparisonLog P Q x y) = coeffC P Q x y := by
  have h := (relativeLog_smooth P Q).congr_of_eventuallyEq (comparisonLog_eq P Q)
  obtain ⟨R,C,hR,hC,hb⟩ := MixedLog.of_smooth h
    (by simp [comparisonLog]) (by simp [comparisonLog]) (comparisonLog_mixed P Q)
  obtain ⟨r,hr,he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((comparisonLog_eq P Q).and (relativeLog_exp P Q))
  refine ⟨min R r,C,lt_min hR hr,hC,fun s hs => hb s (hs.trans (min_le_left _ _)),?_⟩
  intro x y hx hy
  have hm : (x,y) ∈ closedBall (0 : ℝ × ℝ) r := by
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact (max_le hx hy).trans (min_le_right _ _)
  have heq : comparisonLog P Q x y = relativeLog P Q x y := (he hm).1
  rw [heq]
  exact ⟨rfl,(he hm).2⟩

theorem comparisonLog_estimate (P Q : Mat d) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      comparisonC P Q x y * exp (relativeLog P Q x y) = coeffC P Q x y ∧
      ‖relativeLog P Q x y‖ ≤ C * |x| * |y| * (|x|+|y|) := by
  obtain ⟨r,C,hr,hC,hb,he⟩ := comparisonLog_data P Q
  obtain ⟨h⟩ := hb r le_rfl
  refine ⟨r,C,hr,hC,?_⟩
  intro x y hx hy
  obtain ⟨heq,h₁⟩ := he x y hx hy
  rw [←heq]
  exact ⟨h₁,h.bound x y hx hy⟩

#print axioms comparisonLog_mixed
#print axioms comparisonLog_data
#print axioms comparisonLog_estimate
end Flandrin.Graph
