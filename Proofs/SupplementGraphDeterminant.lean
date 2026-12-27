module
public import SupplementGraphPositive
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

@[expose] public section

/-! # The determinant factor with the paper's sign of the symplectic matrix -/
noncomputable section
namespace Flandrin.Graph
open Matrix MeasureTheory FixedCount
open scoped Matrix ComplexInnerProductSpace

variable {d : ℕ} {Q : Matrix (JIx d) (JIx d) ℝ}

def paperJ (d : ℕ) : Matrix (JIx d) (JIx d) ℝ :=
  Matrix.fromBlocks 0 1 (-1) 0

theorem paperJ_eq (d : ℕ) : paperJ d = -Matrix.J (Fin d) ℝ := by
  simp [paperJ,Matrix.J,Matrix.fromBlocks_neg]

theorem cayley_det_frame (f : Frame Q) (t : ℝ) :
    (1 + paperJ d * (t • Q)).det = (1 + paperJ d * (t • frameDiag f.data.r)).det := by
  have hj : frameMat f.data * paperJ d * (frameMat f.data)ᵀ = paperJ d := by
    rw [paperJ_eq,Matrix.mul_neg,Matrix.neg_mul,SymplecticGroup.mem_iff.mp f.symplectic]
  have he : t • frameDiag f.data.r =
      (frameMat f.data)ᵀ * (t • Q) * frameMat f.data := by
    rw [Matrix.mul_smul,Matrix.smul_mul,f.diagonal]
  rw [he,←Matrix.mul_assoc,Matrix.det_one_add_mul_comm _ (frameMat f.data),
    ←Matrix.mul_assoc,←Matrix.mul_assoc,hj]

theorem cayley_det_diag (r : Fin d → ℝ) (t : ℝ) :
    (1 + paperJ d * (t • frameDiag r)).det =
      ∏ i, (1+((r i)⁻¹*t)^2) := by
  let a := fun i => t*((r i)⁻¹)
  have hd : t • frameDiag r =
      Matrix.fromBlocks (Matrix.diagonal a) 0 0 (Matrix.diagonal a) := by
    rw [frameDiag,← Matrix.fromBlocks_diagonal,Matrix.fromBlocks_smul,smul_zero,
      ←Matrix.diagonal_smul]
    rfl
  have h1 : (1 : Matrix (JIx d) (JIx d) ℝ) = Matrix.fromBlocks
      (1 : Matrix (Fin d) (Fin d) ℝ) 0 0 (1 : Matrix (Fin d) (Fin d) ℝ) := Matrix.fromBlocks_one.symm
  rw [hd,paperJ,Matrix.fromBlocks_multiply,h1,Matrix.fromBlocks_add]
  simp only [Matrix.zero_mul,Matrix.one_mul,Matrix.neg_mul,neg_zero,add_zero,zero_add]
  rw [Matrix.det_fromBlocks_one₁₁,Matrix.neg_mul,sub_neg_eq_add,Matrix.diagonal_mul_diagonal,
    ← Matrix.diagonal_one,Matrix.diagonal_add,Matrix.det_diagonal]
  apply Finset.prod_congr rfl
  intro i _
  unfold a
  ring

theorem Frame.det_eq (f : Frame Q) (t : ℝ) :
    (1 + paperJ d * (t • Q)).det = f.factor t ^ 2 := by
  rw [cayley_det_frame f,cayley_det_diag,factor,← Finset.prod_pow]
  exact Finset.prod_congr rfl fun i _ => (Real.sq_sqrt (by positivity)).symm

theorem Frame.weyl_axis (f : Frame Q) (t : ℝ) {F G : PhysicalH d}
    (hF : IsSchwartzWave F) (hG : IsSchwartzWave G) :
    (∫ x, chirp Q t x * wignerPhase F G x ∂phaseVolume d) =
      (Real.sqrt (1 + paperJ d * (t • Q)).det : ℂ)⁻¹ * ⟪G,f.axis t F⟫ := by
  rw [f.det_eq,Real.sqrt_sq (f.factor_pos t).le,←f.axis_pair t hF hG,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (f.factor_pos t).ne')]

#print axioms Frame.det_eq
#print axioms Frame.weyl_axis
end Flandrin.Graph
