module
public import ShearVacuumRotation
@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open Complex MeasureTheory InverseCutoff Graph Filter
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ}

open ContinuousLinearMap
variable (V : PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d)

def reverse (A : PhysOp d) : PhysOp d :=
  LinearMap.mkContinuous
    ({toFun := fun f => star (V.symm (A.adjoint (V (star f))))
      map_add' := by
        intro f g
        simp only [conj_add,map_add]
      map_smul' := by
        intro c f
        simp only [conj_scalar,map_smul,RingHom.id_apply,Complex.conj_conj]} :
      PhysicalH d →ₗ[ℂ] PhysicalH d) ‖A‖ (by
        intro f
        change ‖star (V.symm (A.adjoint (V (star f))))‖ ≤ _
        rw [conj_norm,LinearIsometryEquiv.norm_map]
        simpa only [LinearIsometryEquiv.norm_map,conj_norm] using
          A.adjoint.le_opNorm (V (star f)))

theorem reverse_apply (A : PhysOp d) (f : PhysicalH d) :
    reverse V A f = star (V.symm (A.adjoint (V (star f)))) := rfl

theorem reverse_pair (A : PhysOp d) (f g : PhysicalH d) :
    ⟪g,reverse V A f⟫ = ⟪V (star f),A (V (star g))⟫ := by
  rw [reverse_apply,←inner_star _ g,star_star,← V.inner_map_map,
    LinearIsometryEquiv.apply_symm_apply,adjoint_inner_left]

theorem reverse_norm (A : PhysOp d) : ‖reverse V A‖ = ‖A‖ := by
  apply le_antisymm
  · refine opNorm_le_bound _ (norm_nonneg _) ?_
    intro f
    rw [reverse_apply,conj_norm,LinearIsometryEquiv.norm_map]
    simpa only [LinearIsometryEquiv.norm_map,conj_norm] using
      A.adjoint.le_opNorm (V (star f))
  · rw [← ContinuousLinearMap.adjoint.norm_map A]
    refine opNorm_le_bound _ (norm_nonneg _) ?_
    intro f
    have h := (reverse V A).le_opNorm (star (V.symm f))
    rw [reverse_apply,conj_norm,star_star,LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.norm_map,conj_norm,LinearIsometryEquiv.norm_map] at h
    exact h

theorem reverse_comp (A B : PhysOp d) :
    reverse V (A.comp B) = (reverse V B).comp (reverse V A) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [reverse_apply,adjoint_comp,comp_apply,star_star,LinearIsometryEquiv.apply_symm_apply]

def reversal : PhysOp d →ₗᵢ[ℂ] PhysOp d where
  toFun := reverse V
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    rw [add_apply,inner_add_right,reverse_pair,reverse_pair,reverse_pair,add_apply,inner_add_right]
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro f
    apply ext_inner_left ℂ
    intro g
    simp only [RingHom.id_apply,smul_apply,inner_smul_right,reverse_pair]
  norm_map' := reverse_norm V

#print axioms reverse_pair
#print axioms reverse_norm
#print axioms reverse_comp
#print axioms reversal
end Flandrin.OpposingGlobal.Swap