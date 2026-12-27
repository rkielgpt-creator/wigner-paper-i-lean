module
public import CompareFlow

@[expose] public section

/-! Inverse Cayley coordinates on the chart where S + 1 is invertible. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace Matrix
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ} {S L : Mat d}

def cayleyChart (S : Mat d) := (-paperJ d) * (S-1) * (S+1)⁻¹

theorem paperJ_sq (d : ℕ) : paperJ d * paperJ d = -1 := by
  rw [paperJ_eq,neg_mul_neg,Matrix.J_squared]

theorem cayleyChart_mul (h : IsUnit (S+1).det) :
    cayleyChart S * (S+1) = (-paperJ d) * (S-1) := by
  rw [cayleyChart,Matrix.mul_assoc _ (S+1)⁻¹,Matrix.nonsing_inv_mul _ h,Matrix.mul_one]

theorem cayleyChart_J (h : IsUnit (S+1).det) :
    paperJ d * cayleyChart S * (S+1) = S-1 := by
  rw [Matrix.mul_assoc,cayleyChart_mul h,←Matrix.mul_assoc,Matrix.mul_neg,paperJ_sq,
    neg_neg,Matrix.one_mul]

theorem cayleyChart_regular (h : IsUnit (S+1).det) :
    IsUnit (1 - paperJ d * cayleyChart S).det := by
  apply Matrix.isUnit_det_of_right_inverse
    (B := (1/2 : ℝ) • (S+1))
  rw [Matrix.mul_smul,Matrix.sub_mul,Matrix.one_mul,cayleyChart_J h]
  rw [show S+1-(S-1) = (1:Mat d)+1 by abel,smul_add,←add_smul,
    show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]

theorem cayleyChart_right (h : IsUnit (S+1).det) : cayley (cayleyChart S) = S := by
  have he : (1-paperJ d * cayleyChart S) * S = 1 + paperJ d * cayleyChart S := by
    have hp := cayleyChart_J h
    rw [Matrix.mul_add,Matrix.mul_one] at hp
    rw [Matrix.sub_mul,Matrix.one_mul]
    linear_combination (norm := abel) -hp
  rw [cayley,←he,←Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (cayleyChart_regular h),Matrix.one_mul]

theorem cayleyChart_left (h : IsUnit (1 - paperJ d * L).det)
    (hu : IsUnit (cayley L + 1).det) : cayleyChart (cayley L) = L := by
  have he : (1 - paperJ d * L) * cayley L = 1 + paperJ d * L := by
    rw [cayley,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ h,Matrix.one_mul]
  have hp : cayley L - 1 = paperJ d * L * (cayley L + 1) := by
    rw [Matrix.sub_mul,Matrix.one_mul] at he
    rw [Matrix.mul_add,Matrix.mul_one]
    linear_combination (norm := abel) he
  rw [cayleyChart,hp,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.neg_mul,paperJ_sq,neg_neg,
    Matrix.one_mul,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,Matrix.mul_one]

theorem cayleyChart_symmetric (h : IsUnit (S+1).det)
    (hs : S ∈ Matrix.symplecticGroup (Fin d) ℝ) : (cayleyChart S).IsSymm := by
  have hp : (S+1)ᵀ * (cayleyChart S * (S+1)) = ((S+1)ᵀ * (cayleyChart S * (S+1)))ᵀ := by
    rw [cayleyChart_mul h,paperJ_eq,neg_neg]
    have he := SymplecticGroup.mem_iff'.mp hs
    simp only [Matrix.transpose_mul,Matrix.transpose_add,Matrix.transpose_sub,Matrix.transpose_one,
      Matrix.transpose_transpose,Matrix.J_transpose]
    linear_combination (norm := noncomm_ring) 2*he
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc] at hp
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr h
  have ht := (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_transpose _ h)
  exact (hu.mul_right_cancel (ht.mul_left_cancel hp)).symm

#print axioms cayleyChart_symmetric
#print axioms cayleyChart_left
#print axioms cayleyChart_right
end Flandrin.Graph
