module
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
variable {n:Type*} [Fintype n] [DecidableEq n]
def bLower (H:Matrix n n ℝ) : Matrix (n⊕n) (n⊕n) ℝ := Matrix.fromBlocks (1:Matrix n n ℝ) 0 H 1
def bUpper (H:Matrix n n ℝ) : Matrix (n⊕n) (n⊕n) ℝ := Matrix.fromBlocks (1:Matrix n n ℝ) H 0 1
def bSpatial (A:Matrix n n ℝ) : Matrix (n⊕n) (n⊕n) ℝ := Matrix.fromBlocks A (0:Matrix n n ℝ) 0 (A⁻¹)ᵀ
def bTurn (n:Type*) [Fintype n] [DecidableEq n] : Matrix (n⊕n) (n⊕n) ℝ := Matrix.fromBlocks (0:Matrix n n ℝ) 1 (-1) 0
theorem lower_symp {H:Matrix n n ℝ} (h:H.IsSymm) : bLower H∈Matrix.symplecticGroup n ℝ := by
  rw [bLower,SymplecticGroup.fromBlocks_mem_iff]; simp [Matrix.IsSymm,h.eq]
theorem upper_from_turn (H:Matrix n n ℝ) :
    bUpper H=bTurn n*bLower (-H)*(bTurn n*bTurn n*bTurn n) := by
  simp [bTurn,bLower,bUpper,Matrix.fromBlocks_multiply]
theorem row_symp {A B C D:Matrix n n ℝ} (h:Matrix.fromBlocks A B C D∈Matrix.symplecticGroup n ℝ) :
    A*Bᵀ=B*Aᵀ ∧ A*Dᵀ-B*Cᵀ=1 := by
  have ht:=SymplecticGroup.transpose_mem h
  rw [Matrix.fromBlocks_transpose,SymplecticGroup.fromBlocks_mem_iff] at ht
  simpa using And.intro ht.1 ht.2.2
theorem symp_with_pivot {A B C D:Matrix n n ℝ} (h:Matrix.fromBlocks A B C D∈Matrix.symplecticGroup n ℝ)
    (hu:IsUnit A.det) :
    (C*A⁻¹).IsSymm ∧ (A⁻¹*B).IsSymm ∧ Matrix.fromBlocks A B C D =
      bLower (C*A⁻¹)*bSpatial A*bUpper (A⁻¹*B) := by
  obtain ⟨hac,_,had⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  have hab := (row_symp h).1
  have ht : IsUnit Aᵀ.det := by simpa using hu
  have hk : (A⁻¹)ᵀ*Cᵀ=C*A⁻¹ := by
    rw [Matrix.transpose_nonsing_inv]
    calc
      _ = Aᵀ⁻¹*((Cᵀ*A)*A⁻¹) := by rw [Matrix.mul_assoc Cᵀ,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]
      _ = Aᵀ⁻¹*((Aᵀ*C)*A⁻¹) := by rw [hac]
      _ = _ := by simp only [Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ ht]
  have hb : Bᵀ*(A⁻¹)ᵀ=A⁻¹*B := by
    rw [Matrix.transpose_nonsing_inv]
    calc
      _ = (A⁻¹*(A*Bᵀ))*Aᵀ⁻¹ := by rw [Matrix.nonsing_inv_mul_cancel_left _ _ hu]
      _ = (A⁻¹*(B*Aᵀ))*Aᵀ⁻¹ := by rw [hab]
      _ = _ := by simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ht,Matrix.mul_one]
  refine ⟨by simpa [Matrix.IsSymm,Matrix.transpose_mul] using hk,by simpa [Matrix.IsSymm,Matrix.transpose_mul] using hb,?_⟩
  have hd : D = C*(A⁻¹*B)+(A⁻¹)ᵀ := by
    have ht' : Aᵀ*D = Cᵀ*B+1 := by rw [sub_eq_iff_eq_add] at had; simpa [add_comm] using had
    calc
      _ = (A⁻¹)ᵀ*(Aᵀ*D) := by rw [Matrix.transpose_nonsing_inv,Matrix.nonsing_inv_mul_cancel_left _ _ ht]
      _ = (A⁻¹)ᵀ*(Cᵀ*B+1) := by rw [ht']
      _ = _ := by rw [mul_add,←Matrix.mul_assoc,hk,Matrix.mul_one,Matrix.mul_assoc]
  unfold bLower bSpatial bUpper
  rw [Matrix.fromBlocks_multiply,Matrix.fromBlocks_multiply]
  simp only [Matrix.zero_mul,Matrix.mul_zero,Matrix.one_mul,Matrix.mul_one,add_zero,zero_add,
    Matrix.nonsing_inv_mul_cancel_right _ _ hu,Matrix.mul_nonsing_inv_cancel_left _ _ hu,←hd]
#print axioms symp_with_pivot
end
end Flandrin
