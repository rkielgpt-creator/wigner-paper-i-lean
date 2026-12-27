module
public import FixedCountNormal
public import FixedCountCombined
public import Oriented
@[expose] public section
/-! The oscillator and the flat factors use different coordinate orders.
In the flat factor, the inverse quarter turn sends the new (q,p) to
the old (−p,q). This preserves the symplectic form, including when
either factor is zero-dimensional. -/
noncomputable section
namespace Flandrin.FixedCount
open Matrix
open scoped Matrix
variable {d r n : ℕ}

def unrotate (r n : ℕ) : Phase (r+n) →ₗ[ℝ] Pair r × Pair n where
  toFun x := ((fun i => x (.inl (Fin.castAdd n i)),fun i => x (.inr (Fin.castAdd n i))),
    (fun i => -x (.inr (Fin.natAdd r i)),fun i => x (.inl (Fin.natAdd r i))))
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' t x := by ext <;> simp

theorem unrotate_symplectic (x y : Phase (r+n)) :
    pairing (unrotate r n x).1 (unrotate r n y).1 +
      pairing (unrotate r n x).2 (unrotate r n y).2 = x ⬝ᵥ Jc (r+n) *ᵥ y := by
  simp only [unrotate,LinearMap.coe_mk,AddHom.coe_mk,pairing,Jc,J,neg_mulVec,
    fromBlocks_mulVec,one_mulVec,zero_mulVec,add_zero,zero_add,dotProduct,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,Pi.neg_apply,
    Fin.sum_univ_add,neg_mul,mul_neg,Finset.sum_neg_distrib]
  ring

theorem matrix_symplectic_of_preserves (T : Phase d →ₗ[ℝ] Phase d)
    (h : ∀ x y, T x ⬝ᵥ Jc d *ᵥ T y = x ⬝ᵥ Jc d *ᵥ y) :
    T.toMatrix' ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  have hj (x y : Phase d) :
      x ⬝ᵥ (T.toMatrix'ᵀ * J (Fin d) ℝ * T.toMatrix') *ᵥ y = x ⬝ᵥ (J (Fin d) ℝ) *ᵥ y := by
    rw [← mulVec_mulVec,← mulVec_mulVec,dotProduct_transpose_mulVec,
      LinearMap.toMatrix'_mulVec,LinearMap.toMatrix'_mulVec,dotProduct_comm]
    simpa only [Jc,neg_mulVec,dotProduct_neg,neg_inj] using h x y
  apply SymplecticGroup.mem_iff'.mpr
  apply Matrix.ext_of_mulVec_single
  intro j
  ext i
  simpa only [single_dotProduct,one_mul] using hj (Pi.single i 1) (Pi.single j 1)

theorem canonical_matrix (S : (Pair r × Pair n) ≃ₗ[ℝ] Phase (r+n))
    (hs : ∀ x y, S x ⬝ᵥ Jc (r+n) *ᵥ S y = pairing x.1 y.1 + pairing x.2 y.2) :
    (S.toLinearMap.comp (unrotate r n)).toMatrix' ∈ Matrix.symplecticGroup (Fin (r+n)) ℝ := by
  apply matrix_symplectic_of_preserves
  exact fun x y => (hs _ _).trans (unrotate_symplectic x y)

theorem canonical_apply (S : (Pair r × Pair n) ≃ₗ[ℝ] Phase (r+n))
    (hs : ∀ x y, S x ⬝ᵥ Jc (r+n) *ᵥ S y = pairing x.1 y.1 + pairing x.2 y.2)
    (t : Phase (r+n)) (x : PhaseX (r+n)) :
    splitP _ (affSymp ((splitP _).symm t) _ (canonical_matrix S hs) x) =
      t + S ((qCoord (splitPhase r n x).1, pCoord (splitPhase r n x).1),
        (-(splitPhase r n x).2.2, (splitPhase r n x).2.1)) := by
  rw [affSymp,map_add,sympP_apply,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,
    LinearMap.toMatrix'_mulVec]
  rfl

#print axioms canonical_matrix
#print axioms canonical_apply
end Flandrin.FixedCount
