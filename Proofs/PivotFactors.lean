module
public import SympBlock
public import ShearPivot

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
variable {n:Type*} [Fintype n] [DecidableEq n]
theorem scalar_lower_symm (t:ℝ) : (t•(1:Matrix n n ℝ)).IsSymm := by
  change (t•(1:Matrix n n ℝ))ᵀ=_; simp [Matrix.transpose_smul]
theorem shear_rmul (A B C D:Matrix n n ℝ) (t:ℝ) :
    Matrix.fromBlocks A B C D*bLower (t•1)=Matrix.fromBlocks (A+t•B) B (C+t•D) D := by
  simp [bLower,Matrix.fromBlocks_multiply,Matrix.mul_smul]
theorem symp_pivot_factors (S:Matrix (n⊕n) (n⊕n) ℝ) (h:S∈Matrix.symplecticGroup n ℝ) :
    ∃ (A B C D:Matrix n n ℝ) (t:ℝ),IsUnit A.det ∧
    Matrix.fromBlocks A B C D∈Matrix.symplecticGroup n ℝ ∧ S=Matrix.fromBlocks A B C D*bLower (t•1) := by
  let A:=S.toBlocks₁₁; let B:=S.toBlocks₁₂; let C:=S.toBlocks₂₁; let D:=S.toBlocks₂₂
  have h0 : Matrix.fromBlocks A B C D=S := Matrix.fromBlocks_toBlocks S
  have hb := h0.symm ▸ h
  have hr:=row_symp hb
  obtain ⟨t,ht⟩:=shear_pencil_real A B C D hr.2 hr.1
  refine ⟨A+t•B,B,C+t•D,D,-t,isUnit_iff_ne_zero.mpr ht,?_,?_⟩
  · rw [←shear_rmul,h0]; exact (Matrix.symplecticGroup n ℝ).mul_mem h (lower_symp (scalar_lower_symm t))
  · rw [shear_rmul]; simp [neg_smul,h0]
#print axioms symp_pivot_factors
end
end Flandrin
