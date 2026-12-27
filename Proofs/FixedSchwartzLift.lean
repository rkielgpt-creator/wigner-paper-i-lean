module
public import FixedSchwartzActions
@[expose] public section

/-! The generator factorization of symplectic matrices with the additional
invariant of a Schwartz representative. Only forward preservation is needed. -/

noncomputable section
namespace Flandrin.FixedCount
open Matrix
open scoped Matrix
def HasSchwartzLift {d:ℕ} (S:Matrix (IndexP d) (IndexP d) ℝ) : Prop :=
  ∃U:PhysicalH d≃ₗᵢ[ℂ]PhysicalH d,(∀ {F}, IsSchwartzWave F → IsSchwartzWave (U F)) ∧ ∀F G x,wg (U F) (U G) x=wg F G (S *ᵥ x)
theorem lift_mul {d:ℕ} {S T:Matrix (IndexP d) (IndexP d) ℝ} (hS:HasSchwartzLift S) (hT:HasSchwartzLift T) :
    HasSchwartzLift (S*T) := by
  obtain ⟨U,hU₀,hU⟩:=hS; obtain ⟨V,hV₀,hV⟩:=hT
  refine ⟨U.trans V,fun hf => hV₀ (hU₀ hf),?_⟩; intro F G x
  change wg (V (U F)) (V (U G)) x=_
  rw [hV,hU,Matrix.mulVec_mulVec]
theorem lift_turn {d:ℕ} (hQ : ∀ {F : PhysicalH d}, IsSchwartzWave F → IsSchwartzWave (quarterTurn d F)) : HasSchwartzLift (bTurn (Fin d)) := by
  refine ⟨quarterTurn d,fun hf => hQ hf,?_⟩; intro F G x
  simp only [wg,bTurn,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.one_mulVec,Matrix.neg_mulVec,
    zero_add,add_zero,Sum.elim_comp_inl,Sum.elim_comp_inr]
  exact wigner_quarterTurn F G _ _
theorem lift_lower {d:ℕ} (H:Matrix (Fin d) (Fin d) ℝ) (hh:H.IsSymm) : HasSchwartzLift (bLower H) := by
  refine ⟨chirpUnitary (-H),fun hf => hf.chirp _,?_⟩; intro F G x
  have hn (i j:Fin d) : (-H) i j=(-H) j i := congrArg Neg.neg (hh.apply j i)
  simp only [wg,bLower,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,Matrix.one_mulVec,zero_add,add_zero,Sum.elim_comp_inl,Sum.elim_comp_inr]
  rw [wigner_chirp_hilbert _ hn]
  congr 1
  ext i
  change (x ∘ Sum.inr) i - (∑j,(-H) i j*(x ∘ Sum.inl) j) = (∑j,H i j*(x ∘ Sum.inl) j)+(x ∘ Sum.inr) i
  simp [Matrix.neg_apply,Finset.sum_neg_distrib,add_comm]
theorem lift_upper {d:ℕ} (hQ : ∀ {F : PhysicalH d}, IsSchwartzWave F → IsSchwartzWave (quarterTurn d F)) (H:Matrix (Fin d) (Fin d) ℝ) (hh:H.IsSymm) : HasSchwartzLift (bUpper H) := by
  rw [upper_from_turn]
  exact lift_mul (lift_mul (lift_turn hQ) (lift_lower (-H) hh.neg)) (lift_mul (lift_mul (lift_turn hQ) (lift_turn hQ)) (lift_turn hQ))
theorem lift_spatial {d:ℕ} (A:Matrix (Fin d) (Fin d) ℝ) (hu:IsUnit A.det) : HasSchwartzLift (bSpatial A) := by
  letI : Invertible A := (A.isUnit_iff_isUnit_det.mpr hu).invertible
  let T := A.toLinearEquiv' (inferInstance)
  refine ⟨spatialUnitary T,fun hf => hf.spatial _,?_⟩; intro F G x
  simp only [wg,bSpatial,Matrix.fromBlocks_mulVec,Matrix.zero_mulVec,zero_add,add_zero,Sum.elim_comp_inl,Sum.elim_comp_inr]
  apply wigner_spatial_hilbert T _ _ _ F G _
  intro u
  change (A *ᵥ u) ⬝ᵥ (A⁻¹ᵀ *ᵥ (x ∘ Sum.inr))=u ⬝ᵥ (x ∘ Sum.inr)
  rw [Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hu,Matrix.one_mulVec,dotProduct_comm]
theorem block_hasLift {d:ℕ} (hQ : ∀ {F : PhysicalH d}, IsSchwartzWave F → IsSchwartzWave (quarterTurn d F)) (A B C D:Matrix (Fin d) (Fin d) ℝ) (h:Matrix.fromBlocks A B C D∈Matrix.symplecticGroup (Fin d) ℝ)
    (hu:IsUnit A.det) : HasSchwartzLift (Matrix.fromBlocks A B C D) := by
  obtain ⟨hl,hr,he⟩:=symp_with_pivot h hu; rw [he]; exact lift_mul (lift_mul (lift_lower _ hl) (lift_spatial A hu)) (lift_upper hQ _ hr)

/-- Physical metaplectic covariance (no choice of the phase of the unitary is needed). -/
theorem all_symplectic_hasLift {d:ℕ} (hQ : ∀ {F : PhysicalH d}, IsSchwartzWave F → IsSchwartzWave (quarterTurn d F)) (S:Matrix (IndexP d) (IndexP d) ℝ) (h:S∈Matrix.symplecticGroup (Fin d) ℝ) :
    HasSchwartzLift S := by
  obtain ⟨A,B,C,D,t,hA,h0,he⟩:=symp_pivot_factors S h
  rw [he]
  exact lift_mul (block_hasLift hQ A B C D h0 hA) (lift_lower _ (scalar_lower_symm t))

#print axioms all_symplectic_hasLift
end Flandrin.FixedCount
