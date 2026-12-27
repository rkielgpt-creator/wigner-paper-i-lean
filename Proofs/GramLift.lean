module
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open scoped ComplexInnerProductSpace
noncomputable section
/-- Gram preservation on a total set suffices to obtain a Hilbert-space
isometry from physical space into coefficient space. Neither linear independence
of the overcomplete coherent packets nor surjectivity is assumed or needed. -/
theorem coherent_gram_lift {ι H K:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] (P:ι→H) (U:ι→K)
    (hd:DenseRange (Finsupp.linearCombination ℂ P)) (hG:∀i j,⟪U i,U j⟫=⟪P i,P j⟫) :
    ∃ T:H→ₗᵢ[ℂ]K, ∀i,T (P i)=U i := by
  let F := Finsupp.linearCombination ℂ U
  let E := Finsupp.linearCombination ℂ P
  have hgram (x y:ι→₀ℂ) : ⟪F x,F y⟫=⟪E x,E y⟫ := by
    simp only [F,E,Finsupp.linearCombination_apply,Finsupp.sum_inner,Finsupp.inner_sum,inner_smul_left,inner_smul_right,hG]
  have hnorm (x:ι→₀ℂ) : ‖F x‖ = ‖E x‖ := by
    have hh := congrArg Complex.re (hgram x x)
    change RCLike.re (inner ℂ (F x) (F x)) = RCLike.re (inner ℂ (E x) (E x)) at hh
    rw [inner_self_eq_norm_sq,inner_self_eq_norm_sq] at hh
    nlinarith [norm_nonneg (F x),norm_nonneg (E x)]
  use F.extendOfIsometry hd hnorm
  intro i
  have ht := F.extendOfIsometry_eq hd hnorm (Finsupp.single i 1)
  simpa [E,F] using ht
#print axioms coherent_gram_lift
end
end Flandrin
