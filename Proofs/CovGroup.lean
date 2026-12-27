module
public import SympBlock
public import Rotation
public import ChirpLift
public import SpatialLift
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
namespace Flandrin
open Complex MeasureTheory Matrix
open scoped ComplexInnerProductSpace Matrix
noncomputable section
abbrev IndexP (d:ℕ) := (Fin d) ⊕ (Fin d)
def wg {d:ℕ} (F G:PhysicalH d) (x:IndexP d→ℝ) := wignerN F G (x ∘ Sum.inl) (x ∘ Sum.inr)
def hasPhysicalLift {d:ℕ} (S:Matrix (IndexP d) (IndexP d) ℝ) : Prop :=
  ∃U:PhysicalH d≃ₗᵢ[ℂ]PhysicalH d,∀F G x,wg (U F) (U G) x=wg F G (S *ᵥ x)
theorem lift_mul {d:ℕ} {S T:Matrix (IndexP d) (IndexP d) ℝ} (hS:hasPhysicalLift S) (hT:hasPhysicalLift T) :
    hasPhysicalLift (S*T) := by
  obtain ⟨U,hU⟩:=hS; obtain ⟨V,hV⟩:=hT
  use U.trans V; intro F G x
  change wg (V (U F)) (V (U G)) x=_
  rw [hV,hU,Matrix.mulVec_mulVec]
theorem lift_turn (d:ℕ) : hasPhysicalLift (bTurn (Fin d)) := by
  use quarterTurn d; intro F G x
  simp only [wg,bTurn,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,
    zero_add,add_zero,Sum.elim_comp_inl,Sum.elim_comp_inr]
  exact wigner_quarterTurn F G _ _
theorem lift_lower {d:ℕ} (H:Matrix (Fin d) (Fin d) ℝ) (hh:H.IsSymm) : hasPhysicalLift (bLower H) := by
  use chirpUnitary (-H); intro F G x
  have hn (i j:Fin d) : (-H) i j=(-H) j i := congrArg Neg.neg (hh.apply j i)
  simp only [wg,bLower,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.one_mulVec,zero_add,add_zero,Sum.elim_comp_inl,Sum.elim_comp_inr]
  rw [wigner_chirp_hilbert _ hn]
  congr 1
  ext i
  change (x ∘ Sum.inr) i - (∑j,(-H) i j*(x ∘ Sum.inl) j) = (∑j,H i j*(x ∘ Sum.inl) j)+(x ∘ Sum.inr) i
  simp [Matrix.neg_apply,Finset.sum_neg_distrib,add_comm]
theorem lift_upper {d:ℕ} (H:Matrix (Fin d) (Fin d) ℝ) (hh:H.IsSymm) : hasPhysicalLift (bUpper H) := by
  rw [upper_from_turn]
  exact lift_mul (lift_mul (lift_turn d) (lift_lower (-H) hh.neg)) (lift_mul (lift_mul (lift_turn d) (lift_turn d)) (lift_turn d))
theorem lift_spatial {d:ℕ} (A:Matrix (Fin d) (Fin d) ℝ) (hu:IsUnit A.det) : hasPhysicalLift (bSpatial A) := by
  letI : Invertible A := (A.isUnit_iff_isUnit_det.mpr hu).invertible
  let T := A.toLinearEquiv' (inferInstance)
  use spatialUnitary T; intro F G x
  simp only [wg,bSpatial,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,zero_add,add_zero,Sum.elim_comp_inl,Sum.elim_comp_inr]
  apply wigner_spatial_hilbert T _ _ _ F G _
  intro u
  change (A *ᵥ u) ⬝ᵥ (A⁻¹ᵀ *ᵥ (x ∘ Sum.inr))=u ⬝ᵥ (x ∘ Sum.inr)
  rw [Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec,dotProduct_comm]
theorem block_hasLift {d:ℕ} (A B C D:Matrix (Fin d) (Fin d) ℝ) (h:Matrix.fromBlocks A B C D∈Matrix.symplecticGroup (Fin d) ℝ)
    (hu:IsUnit A.det) : hasPhysicalLift (Matrix.fromBlocks A B C D) := by
  obtain ⟨hl,hr,he⟩:=symp_with_pivot h hu; rw [he]; exact lift_mul (lift_mul (lift_lower _ hl) (lift_spatial A hu)) (lift_upper _ hr)
#print axioms block_hasLift
end
end Flandrin
