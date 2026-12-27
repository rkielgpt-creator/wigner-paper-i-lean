module
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Module Matrix Set
open scoped Matrix BigOperators

/-! Pure linear extraction of the author's actual checked maximal
determinant frame and Cramer coordinate proofs. The reference
space is an arbitrary real vector space with a finite basis. No
Lie ring, Lie algebra, or bracket identity is needed for these
linear parts. This permits applying them to the literal generated
subspace at each separate parameter and scale, before any
numerical rank comparison. -/

variable {I J L : Type*} [AddCommGroup L] [Module ℝ L]
variable [Fintype J] [DecidableEq J]

def oneParamLinearBasisCoordDot (b : Basis J ℝ L) : L →ₗ[ℝ] (J → ℝ) where
  toFun x j := b.repr x j
  map_add' x y := by
    ext j
    simp
  map_smul' r x := by
    ext j
    simp

def oneParamLinearFrameMatrixDot (b : Basis J ℝ L) (v : I → L) (pick : J → I) :
    Matrix J J ℝ := b.toMatrix (fun j => v (pick j))

def oneParamLinearIsMaxFrameDot (b : Basis J ℝ L) (v : I → L) (pick : J → I) : Prop :=
  ∀ p : J → I, |(oneParamLinearFrameMatrixDot b v p).det| ≤ |(oneParamLinearFrameMatrixDot b v pick).det|

def oneParamLinearFrameCoordDot (b : Basis J ℝ L) (v : I → L) (pick : J → I) :
    L →ₗ[ℝ] (J → ℝ) :=
  (Matrix.mulVecLin (oneParamLinearFrameMatrixDot b v pick)⁻¹).comp (oneParamLinearBasisCoordDot b)

theorem oneParamLinear_frame_exists_of_span_top_dot [FiniteDimensional ℝ L]
    (b : Basis J ℝ L) (v : I → L) (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ pick : J → I, (oneParamLinearFrameMatrixDot b v pick).det ≠ 0 := by
  classical
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) := le_of_eq hv.symm
  let T : Set L := (linearIndepOn_empty ℝ (id : L → L)).extend
    (Set.empty_subset (Set.range v))
  let b0 : Basis T ℝ L := Basis.ofSpan htop
  let : Fintype T := FiniteDimensional.fintypeBasisIndex b0
  have hcard : Fintype.card T = Fintype.card J :=
    (Module.finrank_eq_card_basis b0).symm.trans (Module.finrank_eq_card_basis b)
  let e : T ≃ J := Fintype.equivOfCardEq hcard
  let b' : Basis J ℝ L := b0.reindex e
  have hmem : ∀ j : J, ∃ i : I, v i = b' j := by
    intro j
    change b0.reindex e j ∈ Set.range v
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset htop ⟨e.symm j, rfl⟩
  choose pick hpick using hmem
  have hmat : oneParamLinearFrameMatrixDot b v pick = b.toMatrix b' := by
    ext i j
    change b.repr (v (pick j)) i = b.repr (b' j) i
    rw [hpick j]
  refine ⟨pick, ?_⟩
  rw [hmat]
  exact Matrix.det_ne_zero_of_right_inverse (b.toMatrix_mul_toMatrix_flip b')

theorem oneParamLinear_exists_max_frame_dot [Fintype I] [FiniteDimensional ℝ L]
    (b : Basis J ℝ L) (v : I → L) (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ pick : J → I, oneParamLinearIsMaxFrameDot b v pick ∧ (oneParamLinearFrameMatrixDot b v pick).det ≠ 0 := by
  classical
  obtain ⟨p0, hp0⟩ := oneParamLinear_frame_exists_of_span_top_dot b v hv
  let : Nonempty (J → I) := ⟨p0⟩
  obtain ⟨pick, _, hm⟩ := Finset.exists_max_image
    (Finset.univ : Finset (J → I)) (fun p => |(oneParamLinearFrameMatrixDot b v p).det|)
    Finset.univ_nonempty
  have h : oneParamLinearIsMaxFrameDot b v pick := fun p => hm p (Finset.mem_univ _)
  exact ⟨pick, h, abs_pos.mp ((abs_pos.mpr hp0).trans_le (h p0))⟩

theorem oneParamLinear_frame_coord_apply_dot (b : Basis J ℝ L) (v : I → L) (pick : J → I) (x : L) :
    oneParamLinearFrameCoordDot b v pick x =
      (oneParamLinearFrameMatrixDot b v pick)⁻¹ *ᵥ oneParamLinearBasisCoordDot b x := rfl

theorem oneParamLinear_frame_coord_reconstruct_dot
    (b : Basis J ℝ L) (v : I → L) (pick : J → I)
    (hn : (oneParamLinearFrameMatrixDot b v pick).det ≠ 0) (x : L) :
    oneParamLinearFrameMatrixDot b v pick *ᵥ oneParamLinearFrameCoordDot b v pick x = oneParamLinearBasisCoordDot b x := by
  rw [oneParamLinear_frame_coord_apply_dot, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]

omit [Fintype J] [DecidableEq J] in
theorem oneParamLinear_frame_update_dot [Fintype J] [DecidableEq J] (b : Basis J ℝ L) (v : I → L) (pick : J → I)
    (i : J) (j : I) :
    (oneParamLinearFrameMatrixDot b v pick).updateCol i (oneParamLinearBasisCoordDot b (v j)) =
      oneParamLinearFrameMatrixDot b v (Function.update pick i j) := by
  ext a d
  by_cases hd : d = i
  · subst d
    simp [oneParamLinearFrameMatrixDot, oneParamLinearBasisCoordDot, Basis.toMatrix_apply]
  · simp [oneParamLinearFrameMatrixDot, Basis.toMatrix_apply, Matrix.updateCol_ne hd,
      Function.update_of_ne hd]

theorem oneParamLinear_frame_word_coord_abs_dot (b : Basis J ℝ L) (v : I → L) (pick : J → I)
    (hm : oneParamLinearIsMaxFrameDot b v pick) (hn : (oneParamLinearFrameMatrixDot b v pick).det ≠ 0)
    (j : I) (i : J) : |oneParamLinearFrameCoordDot b v pick (v j) i| ≤ 1 := by
  let F := oneParamLinearFrameMatrixDot b v pick
  have h := F.det_smul_inv_mulVec_eq_cramer (oneParamLinearBasisCoordDot b (v j))
    (isUnit_iff_ne_zero.mpr hn)
  have h' := congrFun h i
  rw [Pi.smul_apply, Matrix.cramer_apply, oneParamLinear_frame_update_dot] at h'
  change F.det * oneParamLinearFrameCoordDot b v pick (v j) i =
    (oneParamLinearFrameMatrixDot b v (Function.update pick i j)).det at h'
  have ha := congrArg abs h'
  rw [abs_mul] at ha
  have hF : 0 < |F.det| := abs_pos.mpr hn
  apply le_of_mul_le_mul_left _ hF
  rw [mul_one, ha]
  exact hm _

#check oneParamLinearBasisCoordDot
#print axioms oneParamLinearBasisCoordDot
#check oneParamLinearFrameMatrixDot
#print axioms oneParamLinearFrameMatrixDot
#check oneParamLinearIsMaxFrameDot
#print axioms oneParamLinearIsMaxFrameDot
#check oneParamLinearFrameCoordDot
#print axioms oneParamLinearFrameCoordDot
#check oneParamLinear_frame_exists_of_span_top_dot
#print axioms oneParamLinear_frame_exists_of_span_top_dot
#check oneParamLinear_exists_max_frame_dot
#print axioms oneParamLinear_exists_max_frame_dot
#check oneParamLinear_frame_coord_apply_dot
#print axioms oneParamLinear_frame_coord_apply_dot
#check oneParamLinear_frame_coord_reconstruct_dot
#print axioms oneParamLinear_frame_coord_reconstruct_dot
#check oneParamLinear_frame_update_dot
#print axioms oneParamLinear_frame_update_dot
#check oneParamLinear_frame_word_coord_abs_dot
#print axioms oneParamLinear_frame_word_coord_abs_dot

end Wigner.Supplement51.Parametric
