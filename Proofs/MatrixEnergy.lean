module
public import FrameMatrix

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
theorem qdot_pullback {n:Type*} [Fintype n] (S Q:Matrix n n ℝ) (x y:n→ℝ) :
    qdot (Sᵀ*Q*S) x y=qdot Q (S *ᵥ x) (S *ᵥ y) := by
  unfold qdot; rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,dotProduct_comm]
theorem diag_energy {d:ℕ} (r:Fin d→ℝ) (x:JIx d→ℝ) :
    qdot (frameDiag r) x x=∑i:Fin d,(r i)⁻¹*((x (Sum.inl i))^2+(x (Sum.inr i))^2) := by
  simp only [qdot,frameDiag,Matrix.mulVec_diagonal,dotProduct,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr]
  rw [←Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro i _; ring
#print axioms diag_energy
end
end Flandrin
