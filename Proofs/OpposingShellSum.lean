module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Paper I, supplement §6. The finite shell estimate and its ordered
two-parameter application. OUR-ADAPTATION of the proof in caustic.tex.
All four cutoff families may be noncommuting. The bound for the
middle operators only needs to hold on the retained set of pairs.
-/
noncomputable section
namespace Flandrin.OpposingShell
open ContinuousLinearMap Real
open scoped ComplexInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι ρ : Type*}

/-- A bound on the sum of the positive squares gives the analysis estimate. -/
theorem square_sum_le (s : Finset ι) (P : ι → E →L[ℂ] E) (x : E) :
    ∑ i ∈ s, ‖P i x‖ ^ 2 ≤ ‖∑ i ∈ s, (P i).adjoint ∘L P i‖ * ‖x‖ ^ 2 := by
  let A := ∑ i ∈ s, (P i).adjoint ∘L P i
  have he : (∑ i ∈ s, ‖P i x‖ ^ 2) = (⟪A x, x⟫).re := by
    simp only [A, sum_apply, sum_inner, Complex.re_sum, apply_norm_sq_eq_inner_adjoint_left,
      RCLike.re_to_complex]
  rw [he]
  exact (Complex.re_le_norm _).trans ((norm_inner_le_norm (A x) x).trans
    ((mul_le_mul_of_nonneg_right (A.le_opNorm x) (norm_nonneg x)).trans_eq
      (by rw [sq,mul_assoc])))

/-- Analysis on the right, synthesis on the left. -/
theorem shell_sum_of_analysis (s : Finset ι) (Q H P : ι → E →L[ℂ] E)
    {A B M : ℝ} (hM : 0 ≤ M) (hm : ∀ i ∈ s, ‖H i‖ ≤ M)
    (ha : ∀ x, ∑ i ∈ s, ‖P i x‖ ^ 2 ≤ A * ‖x‖ ^ 2)
    (hb : ∀ y, ∑ i ∈ s, ‖(Q i).adjoint y‖ ^ 2 ≤ B * ‖y‖ ^ 2) :
    ‖∑ i ∈ s, Q i ∘L H i ∘L P i‖ ≤ √B * M * √A := by
  apply opNorm_le_of_re_inner_le (by positivity)
  intro x y hx hy
  have hax := ha x
  have hby := hb y
  rw [hx, one_pow, mul_one] at hax
  rw [hy, one_pow, mul_one] at hby
  rw [RCLike.re_to_complex, sum_apply, sum_inner]
  refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  calc
    _ ≤ ∑ i ∈ s, M * (‖P i x‖ * ‖(Q i).adjoint y‖) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [comp_apply, comp_apply, ← adjoint_inner_right, ← mul_assoc]
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right
        (((H i).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hm i hi) (norm_nonneg _)))
        (norm_nonneg _))
    _ ≤ M * (√A * √B) := by
      rw [← Finset.mul_sum]
      apply mul_le_mul_of_nonneg_left _ hM
      exact (Real.sum_mul_le_sqrt_mul_sqrt s _ _).trans
        (mul_le_mul (Real.sqrt_le_sqrt hax) (Real.sqrt_le_sqrt hby)
          (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = _ := by ring

/-- The displayed bound (sup:shellsum), with M any common operator bound. -/
theorem shell_sum (s : Finset ι) (Q H P : ι → E →L[ℂ] E)
    {M : ℝ} (hM : 0 ≤ M) (hm : ∀ i ∈ s, ‖H i‖ ≤ M) :
    ‖∑ i ∈ s, Q i ∘L H i ∘L P i‖ ≤
      √‖∑ i ∈ s, Q i ∘L (Q i).adjoint‖ * M * √‖∑ i ∈ s, (P i).adjoint ∘L P i‖ := by
  refine shell_sum_of_analysis s Q H P hM hm (square_sum_le s P) ?_
  intro y
  simpa only [adjoint_adjoint] using square_sum_le s (fun i => (Q i).adjoint) y

/-- The final two-index shell estimate at fixed κ. The input first
meets F indexed by ρ, then P indexed by q with ρ fixed. On the dual
side Q is applied first in q, then D in ρ at that q. A subset of the
grid costs the same as the full grid. -/
theorem ordered_two_shell_sum (t : Finset ι) (u : Finset ρ) (s : Finset (ι × ρ))
    (hs : s ⊆ t ×ˢ u) (Q : ι → E →L[ℂ] E) (D F : ρ → E →L[ℂ] E)
    (H P : ι → ρ → E →L[ℂ] E) {A B C L M : ℝ}
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hQ : ∀ y, ∑ q ∈ t, ‖(Q q).adjoint y‖ ^ 2 ≤ A * ‖y‖ ^ 2)
    (hF : ∀ x, ∑ r ∈ u, ‖F r x‖ ^ 2 ≤ B * ‖x‖ ^ 2)
    (hD : ∀ y, ∑ r ∈ u, ‖(D r).adjoint y‖ ^ 2 ≤ C * ‖y‖ ^ 2)
    (hP : ∀ r ∈ u, ∀ x, ∑ q ∈ t, ‖P q r x‖ ^ 2 ≤ L * ‖x‖ ^ 2)
    (hm : ∀ i ∈ s, ‖H i.1 i.2‖ ≤ M) :
    ‖∑ i ∈ s, (Q i.1 ∘L D i.2) ∘L H i.1 i.2 ∘L (P i.1 i.2 ∘L F i.2)‖
      ≤ √(C*A) * M * √(L*B) := by
  refine shell_sum_of_analysis s (fun i => Q i.1 ∘L D i.2) (fun i => H i.1 i.2)
    (fun i => P i.1 i.2 ∘L F i.2) hM hm ?_ ?_
  · intro x
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [Finset.sum_product, Finset.sum_comm]
    simp only [comp_apply]
    refine (Finset.sum_le_sum (fun r hr => hP r hr (F r x))).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hF x) hL
  · intro y
    refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
    rw [Finset.sum_product]
    simp only [adjoint_comp, comp_apply]
    refine (Finset.sum_le_sum (fun q _ => hD ((Q q).adjoint y))).trans ?_
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hQ y) hC

#print axioms square_sum_le
#print axioms shell_sum_of_analysis
#print axioms shell_sum
#print axioms ordered_two_shell_sum
end Flandrin.OpposingShell
