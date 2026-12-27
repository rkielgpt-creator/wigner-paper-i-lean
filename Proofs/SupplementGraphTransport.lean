module
public import SupplementGraphPhysical

@[expose] public section

/-! # Transport through a unitary preserving the oscillator graph -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV FixedCount.Oscillator
open scoped ComplexInnerProductSpace

variable {d : ℕ} {hd : 0 < d} {c C K : ℝ}
  {b : (Fin d → ℕ) → ℝ}

abbrev Lift (d : ℕ) := PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d
abbrev GraphEquiv (d : ℕ) := FockH d ≃L[ℝ] PhysicalH d

def realLift (U : Lift d) : PhysicalH d ≃L[ℝ] PhysicalH d :=
  U.toContinuousLinearEquiv.restrictScalars ℝ

/-- A pair of graph estimates on a dense core. The two inequalities
are needed only before taking the completion. -/
def CoreBounds (hd : 0 < d) (U : Lift d) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∃ C : Submodule ℝ (FockH d), DenseRange (C.subtype : C → FockH d) ∧
    ∃ F G : C →ₗ[ℝ] FockH d, (∀ x : C, ‖F x‖ ≤ K * ‖(x:FockH d)‖) ∧
      (∀ x : C, ‖G x‖ ≤ K * ‖(x:FockH d)‖) ∧
      (∀ x : C, embed hd (F x) = U (embed hd x)) ∧
      (∀ x : C, embed hd (G x) = U.symm (embed hd x))

theorem CoreBounds.transport {U : Lift d} (h : CoreBounds hd U K) :
    ∃ V : FockH d ≃L[ℝ] FockH d, ‖V.toContinuousLinearMap‖ ≤ K ∧
      ‖V.symm.toContinuousLinearMap‖ ≤ K ∧
      (∀ x : FockH d, embed hd (V x) = U (embed hd x)) ∧
      (∀ x : FockH d, embed hd (V.symm x) = U.symm (embed hd x)) := by
  obtain ⟨hk,C,hC,F,G,hF,hG,hf,hg⟩ := h
  exact graph_core_transport_equiv_dot (embed hd) (embed_injective hd) (realLift U)
    C hC F G K K hk hk hF hG hf hg

structure Resolves (hd : 0 < d) (B : GraphEquiv d) (R : ℝ) : Prop where
  nonneg : 0 ≤ R
  symmetric : Symmetric hd B.toContinuousLinearMap
  bound : ∀ v, ‖B.symm v‖ ≤ R * ‖v‖

def Elliptic.transform (h : Elliptic b c C) (U : Lift d) (V : FockH d ≃L[ℝ] FockH d) :
    GraphEquiv d := graph_conjugated_equiv_dot h.domain (realLift U) V

theorem Elliptic.transform_apply (h : Elliptic b c C) (U : Lift d)
    (V : FockH d ≃L[ℝ] FockH d) (x : FockH d) :
    h.transform U V (V x) = U (h.domain x) := by
  change U (h.domain (V.symm (V x))) = _
  rw [V.symm_apply_apply]

theorem Elliptic.resolves (h : Elliptic b c C) (U : Lift d)
    (V : FockH d ≃L[ℝ] FockH d) (hv : ‖V.toContinuousLinearMap‖ ≤ K)
    (he : ∀ x, embed hd (V x) = U (embed hd x)) :
    Resolves hd (h.transform U V) (K*c⁻¹) := by
  have hK := (norm_nonneg _).trans hv
  refine ⟨mul_nonneg hK (inv_nonneg.mpr h.left.le),?_,?_⟩
  · intro x y
    obtain ⟨x,rfl⟩ := V.surjective x
    obtain ⟨y,rfl⟩ := V.surjective y
    change ⟪embed hd (V x),h.transform U V (V y)⟫ =
      ⟪h.transform U V (V x),embed hd (V y)⟫
    rw [he,he,h.transform_apply,h.transform_apply,U.inner_map_map,U.inner_map_map]
    exact h.symmetric hd x y
  · intro v
    change ‖V (h.equiv.symm ((synth d).symm (U.symm v)))‖ ≤ _
    apply (V.toContinuousLinearMap.le_opNorm _).trans
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_right hv (norm_nonneg _)).trans
    apply mul_le_mul_of_nonneg_left _ hK
    exact (h.inverse_bound _).trans_eq (by rw [synth_symm_norm,U.symm.norm_map])

theorem Elliptic.conjugate (h : Elliptic b c C) {U : Lift d} (hu : CoreBounds hd U K) :
    ∃ B : GraphEquiv d, Resolves hd B (K*c⁻¹) ∧ ∀ x : FockH d, ∃ y : FockH d,
      embed hd y = U (embed hd x) ∧
      ∀ k, bargmann d (U.symm (B y)) k = (b k:ℂ) * x k := by
  obtain ⟨V,hv,_,he,_⟩ := hu.transport
  refine ⟨h.transform U V,h.resolves U V hv he,fun x => ⟨V x,he x,fun k => ?_⟩⟩
  rw [h.transform_apply,U.symm_apply_apply]
  change (synth d).symm (synth d (h.forward.operator x)) k = _
  rw [ContinuousLinearEquiv.symm_apply_apply,Diagonal.apply]

#print axioms Elliptic.conjugate
end Flandrin.Graph
