module
public import WignerSupplementActualWordRightLogColumnsDot
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Literal central ℝ² augmentation of the actual matrix
curves. The two original independent translation parameters
are retained, rather than hidden by a character-free
specialization. Four extra dimensions are used so the result
is again in the author's even-dimensional Mat type; the
third and fourth coordinate do not impose ambient rank. -/
noncomputable section
namespace Flandrin.Graph
open Matrix Wigner.SupplementPV
open scoped Matrix.Norms.Operator

def paperCentralPlaneN₁Dot : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j=>if i=0 ∧ j=1 then 1 else 0

def paperCentralPlaneN₂Dot : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j=>if i=0 ∧ j=2 then 1 else 0

def paperCentralPlaneMatrixDot (x y : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  1+x•paperCentralPlaneN₁Dot+y•paperCentralPlaneN₂Dot

@[simp] theorem paperCentralPlaneMatrix_zero_dot : paperCentralPlaneMatrixDot 0 0=1 := by
  simp [paperCentralPlaneMatrixDot]

theorem paperCentralPlaneMatrix_mul_dot (x y u v : ℝ) :
    paperCentralPlaneMatrixDot x y*paperCentralPlaneMatrixDot u v=
      paperCentralPlaneMatrixDot (x+u) (y+v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [paperCentralPlaneMatrixDot,paperCentralPlaneN₁Dot,paperCentralPlaneN₂Dot,
      Matrix.mul_apply,Matrix.one_apply,Fin.sum_univ_succ] <;> ring

theorem paperCentralPlaneMatrix_entries_dot (x y : ℝ) :
    paperCentralPlaneMatrixDot x y 0 1=x ∧ paperCentralPlaneMatrixDot x y 0 2=y := by
  simp [paperCentralPlaneMatrixDot,paperCentralPlaneN₁Dot,paperCentralPlaneN₂Dot]

def paperAugmentationIndexEquivDot (d : ℕ) : (JIx d ⊕ Fin 4) ≃ JIx (d+2) :=
  Fintype.equivOfCardEq (by simp [JIx]; omega)

def paperCentralAugmentMatrixDot {d : ℕ} (Z : Mat d) (x y : ℝ) : Mat (d+2) :=
  Matrix.reindexAlgEquiv ℝ ℝ (paperAugmentationIndexEquivDot d)
    (Matrix.fromBlocks Z 0 0 (paperCentralPlaneMatrixDot x y))

theorem paperCentralAugmentMatrix_mul_dot {d : ℕ} (Z W : Mat d) (x y u v : ℝ) :
    paperCentralAugmentMatrixDot Z x y*paperCentralAugmentMatrixDot W u v =
      paperCentralAugmentMatrixDot (Z*W) (x+u) (y+v) := by
  unfold paperCentralAugmentMatrixDot
  rw [←map_mul,Matrix.fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,paperCentralPlaneMatrix_mul_dot]

theorem paperCentralAugmentMatrix_one_dot (d : ℕ) :
    paperCentralAugmentMatrixDot (1:Mat d) 0 0=1 := by
  simp only [paperCentralAugmentMatrixDot,paperCentralPlaneMatrix_zero_dot,Matrix.fromBlocks_one,map_one]

theorem paperCentralAugmentMatrix_inverse_dot {d : ℕ} (Z : Mat d) (x y : ℝ) (hU : IsUnit Z) :
    IsUnit (paperCentralAugmentMatrixDot Z x y) ∧
      (paperCentralAugmentMatrixDot Z x y)⁻¹=paperCentralAugmentMatrixDot Z⁻¹ (-x) (-y) := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  let A := paperCentralAugmentMatrixDot Z x y
  let B := paperCentralAugmentMatrixDot Z⁻¹ (-x) (-y)
  have hAB : A*B=1 := by
    dsimp only [A,B]
    rw [paperCentralAugmentMatrix_mul_dot,Matrix.mul_nonsing_inv _ hd,add_neg_cancel,add_neg_cancel,
      paperCentralAugmentMatrix_one_dot]
  have hBA : B*A=1 := by
    dsimp only [A,B]
    rw [paperCentralAugmentMatrix_mul_dot,Matrix.nonsing_inv_mul _ hd,neg_add_cancel,neg_add_cancel,
      paperCentralAugmentMatrix_one_dot]
  let U : (Mat (d+2))ˣ := ⟨A,B,hAB,hBA⟩
  refine ⟨U.isUnit,?_⟩
  change (↑U:Mat (d+2))⁻¹=↑U⁻¹
  rw [Matrix.nonsing_inv_eq_ringInverse,Ring.inverse_unit]

/-- Linear block embedding before adding the true affine
central matrix. Finite dimensionality supplies continuity. -/
def paperCentralAugmentBlockLinearDot (d : ℕ) :
    (Mat d × Matrix (Fin 4) (Fin 4) ℝ)→ₗ[ℝ] Mat (d+2) where
  toFun := fun w => Matrix.reindexAlgEquiv ℝ ℝ (paperAugmentationIndexEquivDot d)
    (Matrix.fromBlocks w.1 0 0 w.2)
  map_add' := by
    intro A B
    simp only [Prod.fst_add,Prod.snd_add,←map_add,Matrix.fromBlocks_add,add_zero]
  map_smul' := by
    intro r A
    simp only [←map_smul,Matrix.fromBlocks_smul,smul_zero]
    rfl

theorem paperCentralAugmentMatrix_analyticAt_dot {d : ℕ} (Z : ℝ→Mat d)
    (x y : ℝ→ℝ) (t : ℝ)
    (hZ : AnalyticAt ℝ Z t) (hx : AnalyticAt ℝ x t) (hy : AnalyticAt ℝ y t) :
    AnalyticAt ℝ (fun s=>paperCentralAugmentMatrixDot (Z s) (x s) (y s)) t := by
  let L := (paperCentralAugmentBlockLinearDot d).toContinuousLinearMap
  have hCenter : AnalyticAt ℝ (fun s=>paperCentralPlaneMatrixDot (x s) (y s)) t :=
    (analyticAt_const.add (hx.smul analyticAt_const)).add (hy.smul analyticAt_const)
  exact (L.analyticAt _).comp (hZ.prod hCenter)

/-- The actual symmetric product of the augmented curves has
literal independent center (x,y). The second half curve
therefore contains y/2, not y or a lost modulation. -/
theorem paperCentralAugmentedSymmetricProduct_dot {d : ℕ} (X Y : ℝ→Mat d) (x y : ℝ) :
    paperCentralAugmentMatrixDot (Y y) 0 (y/2) *
      paperCentralAugmentMatrixDot (X x) x 0 *
      paperCentralAugmentMatrixDot (Y y) 0 (y/2) =
        paperCentralAugmentMatrixDot (Y y*X x*Y y) x y := by
  rw [paperCentralAugmentMatrix_mul_dot,paperCentralAugmentMatrix_mul_dot]
  congr 1 <;> ring

/-- Recover the original two actual central coordinates from
the augmented matrix, so arbitrary characters are retained. -/
def paperCentralAugmentCoordinatesDot {d : ℕ} (A : Mat (d+2)) : ℝ×ℝ :=
  let w := (Matrix.reindexAlgEquiv ℝ ℝ (paperAugmentationIndexEquivDot d)).symm A
  (w (Sum.inr 0) (Sum.inr 1),w (Sum.inr 0) (Sum.inr 2))

theorem paperCentralAugmentCoordinates_eq_dot {d : ℕ} (A : Mat d) (x y : ℝ) :
    paperCentralAugmentCoordinatesDot (d:=d) (paperCentralAugmentMatrixDot A x y)=(x,y) := by
  unfold paperCentralAugmentCoordinatesDot paperCentralAugmentMatrixDot
  rw [AlgEquiv.symm_apply_apply]
  exact Prod.ext (paperCentralPlaneMatrix_entries_dot x y).1 (paperCentralPlaneMatrix_entries_dot x y).2

theorem paperCentralAugmentedSymmetric_character_dot {d : ℕ} (X Y : ℝ→Mat d)
    (x y a b : ℝ) :
    let z := paperCentralAugmentCoordinatesDot (d:=d)
      (paperCentralAugmentMatrixDot (Y y) 0 (y/2) *
        paperCentralAugmentMatrixDot (X x) x 0 *
        paperCentralAugmentMatrixDot (Y y) 0 (y/2))
    Complex.exp (Complex.I * ((a*z.1+b*z.2:ℝ):ℂ)) =
      Complex.exp (Complex.I * ((a*x+b*y:ℝ):ℂ)) := by
  rw [paperCentralAugmentedSymmetricProduct_dot,paperCentralAugmentCoordinates_eq_dot]

#print axioms paperCentralPlaneMatrix_mul_dot
#print axioms paperCentralPlaneMatrix_entries_dot
#print axioms paperCentralAugmentMatrix_mul_dot
#print axioms paperCentralAugmentMatrix_one_dot
#print axioms paperCentralAugmentMatrix_inverse_dot
#print axioms paperCentralAugmentMatrix_analyticAt_dot
#print axioms paperCentralAugmentedSymmetricProduct_dot
#print axioms paperCentralAugmentCoordinates_eq_dot
#print axioms paperCentralAugmentedSymmetric_character_dot
end Flandrin.Graph
