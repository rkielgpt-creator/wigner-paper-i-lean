module
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-! Dense-domain representation of a symmetric form bounded by the
Hilbert norms of both inputs. The test space needs no norm. -/

noncomputable section
namespace Flandrin.FixedCount
open Complex
open scoped ComplexInnerProductSpace ComplexConjugate

variable {U H : Type*} [AddCommGroup U] [Module ℂ U]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem selfAdjoint_on_dense (e : U →ₗ[ℂ] H) (hd : DenseRange e)
    (L : H →L[ℂ] H) (h : ∀ u v, ⟪L (e u), e v⟫ = ⟪e u, L (e v)⟫) :
    IsSelfAdjoint L := by
  change star L = L
  rw [ContinuousLinearMap.star_eq_adjoint]
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right]
  have h' (u : U) : (fun z => ⟪L (e u), z⟫) = (fun z => ⟪e u, L z⟫) :=
    hd.equalizer (by fun_prop) (by fun_prop) (funext fun v => h u v)
  exact congrFun (hd.equalizer (g:=fun z => ⟪L z, x⟫) (h:=fun z => ⟪z,L x⟫)
    (by fun_prop) (by fun_prop) (funext fun u => congrFun (h' u) x)) y

theorem bounded_hermitian_extension (e : U →ₗ[ℂ] H) (hd : DenseRange e)
    (B : U →ₗ⋆[ℂ] U →ₗ[ℂ] ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ u v, ‖B u v‖ ≤ C * ‖e u‖ * ‖e v‖)
    (hs : ∀ u v, conj (B u v) = B v u) :
    ∃ L : H →L[ℂ] H, ‖L‖ ≤ C ∧ IsSelfAdjoint L ∧
      ∀ u v, B v u = ⟪e v, L (e u)⟫ := by
  let F (u : U) := (B u).extendOfNorm e
  have hF (u v : U) : F u (e v) = B u v :=
    LinearMap.extendOfNorm_eq hd ⟨C * ‖e u‖,hb u⟩ v
  let T : U →ₗ⋆[ℂ] H →L[ℂ] ℂ :=
    { toFun := F
      map_add' := by
        intro u v
        apply DFunLike.coe_injective
        refine hd.equalizer (F (u+v)).continuous (F u + F v).continuous ?_
        funext w
        change F (u+v) (e w) = F u (e w) + F v (e w)
        rw [hF,hF,hF,map_add,LinearMap.add_apply]
      map_smul' := by
        intro c u
        apply DFunLike.coe_injective
        refine hd.equalizer (F (c • u)).continuous (conj c • F u).continuous ?_
        funext w
        change F (c • u) (e w) = conj c • F u (e w)
        rw [hF,hF,map_smulₛₗ,LinearMap.smul_apply] }
  have ht (u : U) : ‖T u‖ ≤ C * ‖e u‖ :=
    LinearMap.opNorm_extendOfNorm_le (f := B u) hd (mul_nonneg hC (norm_nonneg _)) (hb u)
  let A := T.extendOfNorm e
  let L := InnerProductSpace.continuousLinearMapOfBilin A
  have he (u v : U) : ⟪L (e u),e v⟫ = B u v := by
    rw [show ⟪L (e u),e v⟫ = A (e u) (e v) from
      InnerProductSpace.continuousLinearMapOfBilin_apply A _ _]
    rw [show A (e u) = T u from LinearMap.extendOfNorm_eq hd ⟨C,ht⟩ u]
    exact hF _ _
  have he' (u v : U) : B v u = ⟪e v,L (e u)⟫ := by
    rw [← inner_conj_symm,he,hs]
  refine ⟨L,?_,selfAdjoint_on_dense e hd L (fun u v => (he u v).trans (he' v u)),he'⟩
  calc
    ‖L‖ = ‖A‖ := ContinuousLinearMap.opNorm_linearIsometryEquiv_comp
      (InnerProductSpace.toDual ℂ H).symm A
    _ ≤ C := LinearMap.opNorm_extendOfNorm_le hd hC ht

#print axioms bounded_hermitian_extension
end Flandrin.FixedCount

