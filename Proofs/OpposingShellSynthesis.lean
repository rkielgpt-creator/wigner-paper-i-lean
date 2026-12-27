module
public import OpposingShellBessel

@[expose] public section

noncomputable section
namespace Flandrin.OpposingShell
open Real Finset
open scoped ComplexConjugate InnerProductSpace
variable {ι κ τ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable {A B : ι → E →L[ℂ] E} {C D M : ℝ}

theorem op_sum_apply (s : Finset ι) (A : ι → E →L[ℂ] E) (x : E) :
    (∑ i ∈ s, A i) x = ∑ i ∈ s, A i x :=
  map_sum (ContinuousLinearMap.apply ℂ E x) A s

open ContinuousLinearMap
variable [CompleteSpace E]

theorem synthesis (hb : Bessel (fun i => adjoint (B i)) D)
    (s : Finset ι) (v : ι → E) :
    ‖∑ i ∈ s, B i (v i)‖ ≤ D*√(∑ i ∈ s, ‖v i‖^2) := by
  let y := ∑ i ∈ s, B i (v i)
  have hy : ‖y‖^2 ≤ ‖y‖*(D*√(∑ i ∈ s, ‖v i‖^2)) := by
    calc
      _ = ‖⟪y,y⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K,norm_pow]; simp
      _ = ‖∑ i ∈ s, ⟪adjoint (B i) y,v i⟫_ℂ‖ := by
        simp only [adjoint_inner_left,← inner_sum]
        rfl
      _ ≤ ∑ i ∈ s, ‖adjoint (B i) y‖ * ‖v i‖ :=
        (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_inner_le_norm _ _)
      _ ≤ _ := by
        refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
        rw [← mul_assoc ‖y‖,mul_comm ‖y‖ D]
        exact mul_le_mul_of_nonneg_right (hb.root s y) (sqrt_nonneg _)
  change ‖y‖ ≤ _
  rcases (norm_nonneg y).eq_or_lt with h|h
  · rw [← h];exact mul_nonneg hb.nonneg (sqrt_nonneg _)
  · rw [sq] at hy
    exact le_of_mul_le_mul_left hy h

theorem blocks (ha : Bessel A C) (hb : Bessel (fun i => adjoint (B i)) D)
    (s : Finset ι) {H : ι → E →L[ℂ] E} (hM : 0 ≤ M) (hh : ∀ i ∈ s, ‖H i‖ ≤ M) :
    ‖∑ i ∈ s, (B i).comp ((H i).comp (A i))‖ ≤ D*M*C := by
  refine opNorm_le_bound _ (mul_nonneg (mul_nonneg hb.nonneg hM) ha.nonneg) ?_
  intro x
  rw [op_sum_apply]
  have hi : ∑ i ∈ s, ‖H i (A i x)‖^2 ≤ (M*(C*‖x‖))^2 := by
    calc
      _ ≤ ∑ i ∈ s, (M*‖A i x‖)^2 := sum_le_sum fun i h =>
        pow_le_pow_left₀ (norm_nonneg _) ((H i).le_of_opNorm_le (hh i h) _) _
      _ = M^2 * ∑ i ∈ s, ‖A i x‖^2 := by simp only [mul_pow,Finset.mul_sum]
      _ ≤ M^2 * (C*‖x‖)^2 := mul_le_mul_of_nonneg_left (ha.square _ _) (sq_nonneg _)
      _ = _ := (mul_pow _ _ _).symm
  have hs := (Real.sqrt_le_sqrt hi).trans_eq
    (Real.sqrt_sq (mul_nonneg hM (mul_nonneg ha.nonneg (norm_nonneg _))))
  refine (synthesis hb s (fun i => H i (A i x))).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left hs hb.nonneg

end Flandrin.OpposingShell
