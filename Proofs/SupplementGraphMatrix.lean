module
public import SupplementGraphBilinear
public import Mathlib.Analysis.CStarAlgebra.Matrix

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

def doubled (a : Fin d → ℝ) : Mat d := Matrix.diagonal (Sum.elim a a)

theorem matrix_expand (M : Mat d) (a : Fin d → ℝ) :
    M * doubled a * Mᵀ =
      ∑ j, Sum.elim a a j • Matrix.vecMulVec (M *ᵥ basis j) (M *ᵥ basis j) := by
  ext i k
  rw [Matrix.mul_apply,Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [doubled,Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.smul_apply,
    Matrix.vecMulVec_apply,basis,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.col_apply,
    smul_eq_mul]
  ring

theorem phi_quant (hd : 0 < d) (M : Mat d) (a : Fin d → ℝ) :
    phi hd (M * doubled a * Mᵀ) = quant hd M a := by
  rw [matrix_expand,map_sum,quant,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,map_smul,phi_square,Complex.coe_smul,smul_add,
    Finset.sum_add_distrib,Finset.smul_sum]
  congr 1 <;> exact Finset.sum_congr rfl (fun _ _ => smul_comm _ _ _)

theorem doubled_one : doubled (1 : Fin d → ℝ) = 1 := by
  have h : Sum.elim (1 : Fin d → ℝ) (1 : Fin d → ℝ) = fun _ => (1:ℝ) := by
    ext i
    cases i <;> rfl
  rw [doubled,h,Matrix.diagonal_one]

theorem j_commutes (a : Fin d → ℝ) :
    Matrix.J (Fin d) ℝ * doubled a = doubled a * Matrix.J (Fin d) ℝ := by
  ext i j
  rw [doubled,Matrix.mul_diagonal,Matrix.diagonal_mul]
  cases i <;> cases j <;> simp [Matrix.J,Matrix.one_apply] <;> split <;> simp_all

def rotate (Q : Mat d) := Matrix.J (Fin d) ℝ * Q * (Matrix.J (Fin d) ℝ)ᵀ

theorem rotate_diag (a : Fin d → ℝ) : rotate (doubled a) = doubled a := by
  rw [rotate,j_commutes,Matrix.mul_assoc,Matrix.J_transpose,Matrix.mul_neg,Matrix.J_squared,
    neg_neg,Matrix.mul_one]

theorem rotate_pull {M : Mat d} (hm : M ∈ Matrix.symplecticGroup (Fin d) ℝ)
    (Q : Mat d) : rotate Q = M * rotate (Mᵀ * Q * M) * Mᵀ := by
  have h := SymplecticGroup.mem_iff.mp hm
  have ht := congrArg Matrix.transpose h
  rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,←Matrix.mul_assoc] at ht
  unfold rotate
  nth_rw 1 [←h]
  nth_rw 1 [←ht]
  simp only [Matrix.mul_assoc]

#print axioms phi_quant
#print axioms rotate_pull
end Flandrin.Graph
