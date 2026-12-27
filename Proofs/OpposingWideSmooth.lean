module
public import OpposingWideDirection
public import WignerOpposingTubeArbitraryIBPDot

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set Flandrin.InverseCutoff
open scoped ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : E × ℝ → ℂ}

theorem slice_smooth (hf : ContDiff ℝ ∞ F) (n : ℕ) :
    ContDiff ℝ ∞ (fun p : E × ℝ => iteratedDeriv n (fun t => F (p.1,t)) p.2) := by
  induction n with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ n ih =>
    let G := fun p : E × ℝ => iteratedDeriv n (fun t => F (p.1,t)) p.2
    have h (p : E × ℝ) :
        iteratedDeriv (n+1) (fun t => F (p.1,t)) p.2 = fderiv ℝ G p (0,1) := by
      rw [iteratedDeriv_succ]
      exact ((ih.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
        (f:=fun t => (p.1,t)) p.2
        (HasDerivAt.prodMk (hasDerivAt_const p.2 p.1) (hasDerivAt_id' p.2))).deriv
    simp_rw [h]
    exact (ih.fderiv_right (m:=∞) (by simp)).clm_apply contDiff_const

theorem compact_slices (hf : ContDiff ℝ ∞ F) {D : Set E} (hd : IsCompact D)
    {S : Set ℝ} (hs : IsCompact S) (N : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p ∈ D, ∀ t ∈ S, ∀ j ≤ N,
      ‖iteratedDeriv j (fun x => F (p,x)) t‖ ≤ B := by
  have h (j : ℕ) := (hd.prod hs).exists_bound_of_continuousOn
    (slice_smooth hf j).continuous.continuousOn
  choose C hC using h
  refine ⟨∑ j ∈ Finset.range (N+1), |C j|,Finset.sum_nonneg fun _ _ => abs_nonneg _,?_⟩
  intro p hp t ht j hj
  refine ((hC j (p,t) ⟨hp,ht⟩).trans (le_abs_self _)).trans ?_
  exact Finset.single_le_sum (f := fun j => |C j|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

end

/-- A smooth extension of the reciprocal off a prescribed neighborhood of zero. -/
def reciprocal (r x : ℝ) : ℝ := x / (x^2 + inverseBump (2*x/r))

theorem reciprocal_smooth (r : ℝ) : ContDiff ℝ ∞ (reciprocal r) := by
  have hc : ContDiff ℝ ∞ (fun x : ℝ => inverseBump (2*x/r)) :=
    inverseBump.contDiff.comp (show ContDiff ℝ ∞ (fun x : ℝ => 2*x/r) by fun_prop)
  refine ContDiff.div contDiff_id ((contDiff_id.pow 2).add hc) ?_
  intro x
  by_cases h : x = 0
  · subst x
    simp only [mul_zero,zero_div]
    rw [inverseBump.one_of_mem_closedBall (by simp [inverseBump])]
    norm_num
  · exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) inverseBump.nonneg).ne'

theorem reciprocal_eq {r x : ℝ} (hr : 0 < r) (hx : r ≤ |x|) : reciprocal r x = x⁻¹ := by
  have hz : 2 ≤ |2*x/r| := by
    rw [abs_div,abs_of_pos hr,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),le_div_iff₀ hr]
    linarith
  have hn := (abs_pos.mp (hr.trans_le hx))
  rw [reciprocal,inverseBump.zero_of_le_dist (by rw [Real.dist_eq,sub_zero]; exact hz),add_zero]
  field_simp

#print axioms slice_smooth
#print axioms compact_slices
#print axioms reciprocal_smooth
#print axioms reciprocal_eq
end Wigner.Opposing.Tube.Wide
