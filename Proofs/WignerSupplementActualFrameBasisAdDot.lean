module
public import WignerSupplementNormalizedExpAdjointDot
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.Basis

@[expose] public section

/-! Actual basis and coordinate realization of a nonsingular
maximal determinant frame. Its algebraic coordinate inverse
is exactly the already used gradedFrameCoordDot, and its
normalized commutator operators have bounded operator norms
from the actual bounded structure constants, not from an
ambient inverse-frame norm. -/
noncomputable section
namespace Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Matrix
open scoped BigOperators

variable {L I J : Type*} [LieRing L] [LieAlgebra ℝ L] [Fintype J] [DecidableEq J]

/-- Exact coordinate equivalence of the selected nonzero frame.
No maximality is required for this algebraic realization. -/
def paperFrameCoordEquivDot (b : Module.Basis J ℝ L) (v : I → L) (pick : J → I)
    (hn : (gradedFrameMatrixDot b v pick).det≠0) : L ≃ₗ[ℝ] (J → ℝ) :=
  b.equivFun.trans (Matrix.toLin'OfInv
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn))
    (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn)))

theorem paperFrameCoordEquiv_apply_dot (b : Module.Basis J ℝ L) (v : I → L) (pick : J → I)
    (hn : (gradedFrameMatrixDot b v pick).det≠0) (x : L) :
    paperFrameCoordEquivDot b v pick hn x = gradedFrameCoordDot b v pick x := by
  rw [graded_frame_coord_apply_dot]
  rfl

def paperFrameBasisDot (b : Module.Basis J ℝ L) (v : I → L) (pick : J → I)
    (hn : (gradedFrameMatrixDot b v pick).det≠0) : Module.Basis J ℝ L :=
  Module.Basis.ofEquivFun (paperFrameCoordEquivDot b v pick hn)

/-- The actual basis vectors are exactly the selected words,
not merely an abstract invertible change of coordinates. -/
theorem paperFrameBasis_apply_dot (b : Module.Basis J ℝ L) (v : I → L) (pick : J → I)
    (hn : (gradedFrameMatrixDot b v pick).det≠0) (j : J) :
    paperFrameBasisDot b v pick hn j = v (pick j) := by
  unfold paperFrameBasisDot
  rw [Module.Basis.coe_ofEquivFun]
  change b.equivFun.symm ((gradedFrameMatrixDot b v pick)*ᵥ(Pi.single j 1)) = v (pick j)
  apply b.equivFun.injective
  rw [LinearEquiv.apply_symm_apply,Matrix.mulVec_single_one]
  funext i
  rw [Matrix.col_apply,gradedFrameMatrixDot,Module.Basis.toMatrix_apply,b.equivFun_apply]

theorem paperFrameBasis_equivFun_dot (b : Module.Basis J ℝ L) (v : I → L) (pick : J → I)
    (hn : (gradedFrameMatrixDot b v pick).det≠0) (x : L) :
    (paperFrameBasisDot b v pick hn).equivFun x = gradedFrameCoordDot b v pick x := by
  rw [paperFrameBasisDot,Module.Basis.equivFun_ofEquivFun,paperFrameCoordEquiv_apply_dot]

/-- The actual normalized commutator operator in a genuine
finite basis, on the Euclidean coordinate array with sup norm. -/
def paperBasisAdOperatorDot (b : Module.Basis J ℝ L) (i : J) :
    (J → ℝ) →L[ℝ] (J → ℝ) :=
  ((b.equivFun.toLinearMap.comp (paperLiePureBracketDot (b i))).comp
    b.equivFun.symm.toLinearMap).toContinuousLinearMap

@[simp] theorem paperBasisAdOperator_apply_dot {L J : Type*} [LieRing L] [LieAlgebra ℝ L] [Fintype J] [DecidableEq J] (b : Module.Basis J ℝ L) (i : J) (a : J → ℝ) :
    paperBasisAdOperatorDot b i a = b.equivFun ⁅b i,b.equivFun.symm a⁆ := rfl

theorem paperBasisAdOperator_apply_basisExpansion_dot (b : Module.Basis J ℝ L)
    (i : J) (a : J → ℝ) :
    paperBasisAdOperatorDot b i a = ∑ j : J, a j • b.equivFun ⁅b i,b j⁆ := by
  rw [paperBasisAdOperator_apply_dot,Module.Basis.equivFun_symm_apply]
  change b.equivFun (paperLiePureBracketDot (b i) (∑ j : J,a j • b j)) = _
  rw [map_sum,map_sum]
  simp only [map_smul,paperLiePureBracket_apply_dot]

/-- A uniform bound on each coordinate of the actual basis
bracket gives an operator bound m*C in the sup coordinate norm. -/
theorem paperBasisAdOperator_norm_le_dot (b : Module.Basis J ℝ L) (C : ℝ) (hC : 0≤C)
    (hbr : ∀ i j l, |b.equivFun ⁅b i,b j⁆ l|≤C) (i : J) :
    ‖paperBasisAdOperatorDot b i‖ ≤ (Fintype.card J:ℝ)*C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro a
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro l
  rw [paperBasisAdOperator_apply_basisExpansion_dot,Finset.sum_apply,Real.norm_eq_abs]
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    _ ≤ ∑ j : J, |a j*b.equivFun ⁅b i,b j⁆ l| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : J, ‖a‖*C := by
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul]
      exact mul_le_mul (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm a j)
        (hbr i j l) (abs_nonneg _) (norm_nonneg _)
    _ = _ := by simp [nsmul_eq_mul]; ring

#print axioms paperFrameCoordEquiv_apply_dot
#print axioms paperFrameBasis_apply_dot
#print axioms paperFrameBasis_equivFun_dot
#print axioms paperBasisAdOperator_apply_basisExpansion_dot
#print axioms paperBasisAdOperator_norm_le_dot
end Wigner.SupplementPV.AnalyticWordControlDot

namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open scoped Matrix.Norms.Operator
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

variable {d m : ℕ} (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G)

def paperBasisAmbientCoordinateDot (q : Mat d →ₗ[ℝ] G) :
    Mat d →L[ℝ] (Fin m → ℝ) := (b.equivFun.toLinearMap.comp q).toContinuousLinearMap

@[simp] theorem paperBasisAmbientCoordinate_apply_dot (q : Mat d →ₗ[ℝ] G) (v : Mat d) :
    paperBasisAmbientCoordinateDot G b q v = b.equivFun (q v) := rfl

def paperBasisAmbientEmbeddingDot :
    (Fin m → ℝ) →L[ℝ] Mat d :=
  (G.toSubmodule.subtype.comp b.equivFun.symm.toLinearMap).toContinuousLinearMap

@[simp] theorem paperBasisAmbientEmbedding_apply_dot (a : Fin m → ℝ) :
    paperBasisAmbientEmbeddingDot G b a = (b.equivFun.symm a:Mat d) := rfl

theorem paperBasisEmbedding_coordinate_mem_dot (q : Mat d →ₗ[ℝ] G)
    (hq : ∀ v : G,q (v:Mat d)=v) (v : Mat d) (hv : v∈G) :
    paperBasisAmbientEmbeddingDot G b (paperBasisAmbientCoordinateDot G b q v)=v := by
  let w : G := ⟨v,hv⟩
  rw [paperBasisAmbientEmbedding_apply_dot,paperBasisAmbientCoordinate_apply_dot,
    LinearEquiv.symm_apply_apply,show q v=w from hq w]

/-- Actual coordinate intertwiner for the Lie bracket with a
basis generator. Its validity is only required on G. -/
theorem paperBasisCoordinate_ad_intertwines_dot (q : Mat d →ₗ[ℝ] G)
    (hq : ∀ v : G,q (v:Mat d)=v) (i : Fin m) (v : Mat d) (hv : v∈G) :
    paperBasisAmbientCoordinateDot G b q ((b i:Mat d)*v-v*(b i:Mat d)) =
      paperBasisAdOperatorDot b i (paperBasisAmbientCoordinateDot G b q v) := by
  let w : G := ⟨v,hv⟩
  have h : q ((b i:Mat d)*v-v*(b i:Mat d))=⁅b i,w⁆ := hq ⁅b i,w⁆
  simp only [paperBasisAmbientCoordinate_apply_dot,paperBasisAdOperator_apply_dot,
    LinearEquiv.symm_apply_apply,show q v=w from hq w,h]

#print axioms paperBasisEmbedding_coordinate_mem_dot
#print axioms paperBasisCoordinate_ad_intertwines_dot
end Flandrin.Graph
