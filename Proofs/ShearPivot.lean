module
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Matrix Complex Polynomial
open scoped Matrix Polynomial
noncomputable section
variable {n:Type*} [Fintype n] [DecidableEq n]
theorem gram_rows_positive (A B C D:Matrix n n ℝ) (h:A*Dᵀ-B*Cᵀ=1) :
    (A*Aᵀ+B*Bᵀ).PosDef := by
  let Y:=Matrix.fromCols A B
  let K:=Matrix.fromRows Dᵀ (-Cᵀ)
  have hK : Y*K=1 := by simpa only [Y,K,Matrix.fromCols_mul_fromRows,Matrix.mul_neg,←sub_eq_add_neg] using h
  have hi : Function.Injective Y.vecMul := by
    intro x y e; have he:=congrArg (fun z=>(z ᵥ* K)) e
    simpa only [Matrix.vecMul_vecMul,hK,Matrix.vecMul_one] using he
  have hY := Matrix.PosDef.mul_conjTranspose_self Y hi
  simpa [Y,Matrix.transpose_fromCols,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose,Matrix.fromCols_mul_fromRows] using hY
def cplxMat (A:Matrix n n ℝ) : Matrix n n ℂ := Complex.ofRealHom.mapMatrix A
theorem cplxMat_add (A B:Matrix n n ℝ) : cplxMat (A+B)=cplxMat A+cplxMat B := by
  ext i j; exact Complex.ofReal_add _ _
theorem cplxMat_mul (A B:Matrix n n ℝ) : cplxMat (A*B)=cplxMat A*cplxMat B := by
  exact Complex.ofRealHom.mapMatrix.map_mul A B
theorem cplxMat_ctrans (A:Matrix n n ℝ) : (cplxMat A)ᴴ=cplxMat Aᵀ := by
  ext i j; exact Complex.conj_ofReal _
theorem pencil_invertible_I (A B C D:Matrix n n ℝ) (h:A*Dᵀ-B*Cᵀ=1) (hS:A*Bᵀ=B*Aᵀ) :
    (cplxMat A+I • cplxMat B).det≠0 := by
  let M:=cplxMat A+I • cplxMat B
  have hS' : cplxMat A*cplxMat Bᵀ=cplxMat B*cplxMat Aᵀ := by
    simpa only [cplxMat_mul] using congrArg cplxMat hS
  have hm : M*Mᴴ=cplxMat (A*Aᵀ+B*Bᵀ) := by
    unfold M; rw [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,cplxMat_ctrans,cplxMat_ctrans]
    simp only [star_def,Complex.conj_I,add_mul,mul_add,Matrix.mul_smul,Matrix.smul_mul,smul_smul,
      mul_neg,Complex.I_mul_I,one_smul,neg_smul,hS',cplxMat_add,cplxMat_mul]
    abel
  have hN : (cplxMat (A*Aᵀ+B*Bᵀ)).det≠0 := by
    rw [cplxMat,←RingHom.map_det]; exact Complex.ofReal_ne_zero.mpr (gram_rows_positive A B C D h).det_pos.ne'
  rw [←hm,Matrix.det_mul] at hN
  exact left_ne_zero_of_mul hN
theorem shear_pencil_real (A B C D:Matrix n n ℝ) (h:A*Dᵀ-B*Cᵀ=1) (hS:A*Bᵀ=B*Aᵀ) :
    ∃ t:ℝ,(A+t • B).det≠0 := by
  let P : Matrix n n ℝ[X] := fun i j=>Polynomial.C (A i j) + Polynomial.X*Polynomial.C (B i j)
  have hr (t:ℝ) : P.det.eval t=(A+t • B).det := by
    change (evalRingHom t) P.det=_; rw [RingHom.map_det]
    congr 1; ext i j
    change (evalRingHom t) (Polynomial.C (A i j) + Polynomial.X*Polynomial.C (B i j)) = A i j+t*B i j
    change (Polynomial.C (A i j) + Polynomial.X*Polynomial.C (B i j)).eval t=_
    rw [eval_add,eval_mul,eval_C,eval_X,eval_C]
  have hc : (aeval (R:=ℝ) I) P.det=(cplxMat A+I • cplxMat B).det := by
    rw [AlgHom.map_det]; congr 1; ext i j
    change (aeval (R:=ℝ) I) (Polynomial.C (A i j) + Polynomial.X*Polynomial.C (B i j)) = ↑(A i j)+I*↑(B i j)
    rw [map_add,map_mul,aeval_C,aeval_X,aeval_C]; rfl
  by_contra! h0
  have hz : P.det=0 := Polynomial.funext fun t=>by rw [hr,h0,Polynomial.eval_zero]
  rw [hz,map_zero] at hc
  exact pencil_invertible_I A B C D h hS hc.symm
#print axioms shear_pencil_real
end
end Flandrin
