module
public import Mathlib.Analysis.Normed.Operator.Extend
public import Mathlib.Topology.DenseEmbedding

@[expose] public section

/-! Common graph-domain transport from actual dense core estimates.
If U and U⁻¹ preserve the graph domain on the dense core and their
graph norms are controlled there, then they induce inverse bounded
maps of the completed graph domain. This avoids assuming the desired
common-domain equality in the Williamson step of (5.2). -/

namespace Wigner.SupplementPV

variable {D H : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
variable [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Actual extension identity from graph-core transport data. -/
theorem graph_core_transport_extension_dot
    (J : D→L[ℝ] H) (U : H→L[ℝ] H) (C : Submodule ℝ D)
    (hC : DenseRange (C.subtype : C→D))
    (F : C→ₗ[ℝ] D) (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ x:C, ‖F x‖ ≤ K*‖(x:D)‖)
    (hact : ∀ x:C, J (F x)=U (J x)) :
    ∃ T : D→L[ℝ] D, ‖T‖ ≤ K ∧ ∀ x:D, J (T x)=U (J x) := by
  let T : D→L[ℝ] D := F.extendOfNorm C.subtype
  have hT (x : C) : T x = F x :=
    LinearMap.extendOfNorm_eq hC ⟨K,hbound⟩ x
  have hnorm : ‖T‖ ≤ K := LinearMap.opNorm_extendOfNorm_le hC hK hbound
  refine ⟨T,hnorm,?_⟩
  have he : (fun x:D => J (T x)) = (fun x:D => U (J x)) := by
    apply hC.equalizer (J.continuous.comp T.continuous) (U.continuous.comp J.continuous)
    funext x
    exact (congrArg J (hT x)).trans (hact x)
  exact congrFun he

/-- Prove global common-domain invariance, with inverse, from the two
dense actual core estimates. No hypothesis asserting U(D)=D. -/
theorem graph_core_transport_equiv_dot
    (J : D→L[ℝ] H) (hJ : Function.Injective J)
    (U : H≃L[ℝ] H) (C : Submodule ℝ D)
    (hC : DenseRange (C.subtype : C→D))
    (F G : C→ₗ[ℝ] D) (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hF : ∀ x:C, ‖F x‖ ≤ K*‖(x:D)‖) (hG : ∀ x:C, ‖G x‖ ≤ L*‖(x:D)‖)
    (hFact : ∀ x:C, J (F x)=U (J x)) (hGact : ∀ x:C, J (G x)=U.symm (J x)) :
    ∃ V : D≃L[ℝ] D,
      ‖(V : D→L[ℝ] D)‖ ≤ K ∧ ‖(V.symm : D→L[ℝ] D)‖ ≤ L ∧
      (∀ x:D, J (V x)=U (J x)) ∧ (∀ x:D, J (V.symm x)=U.symm (J x)) := by
  obtain ⟨T,hnT,hT⟩ := graph_core_transport_extension_dot J (U:H→L[ℝ] H) C hC F K hK hF hFact
  obtain ⟨S,hnS,hS⟩ := graph_core_transport_extension_dot J (U.symm:H→L[ℝ] H) C hC G L hL hG hGact
  have hleft (x : D) : S (T x)=x := hJ (by rw [hS,hT];exact U.symm_apply_apply _)
  have hright (x : D) : T (S x)=x := hJ (by rw [hT,hS];exact U.apply_symm_apply _)
  let V : D≃L[ℝ] D :=
    { toLinearEquiv :=
        { toFun := T
          invFun := S
          left_inv := hleft
          right_inv := hright
          map_add' := T.map_add
          map_smul' := T.map_smul }
      continuous_toFun := T.continuous
      continuous_invFun := S.continuous }
  exact ⟨V,hnT,hnS,hT,hS⟩

omit [CompleteSpace D] in
/-- Domain membership is preserved in both directions, a literal range
statement independent of any coordinates or basis. -/
theorem graph_core_transport_range_dot
    (J : D→L[ℝ] H) (U : H≃L[ℝ] H) (V : D≃L[ℝ] D)
    (hV : ∀ x:D,J (V x)=U (J x))
    (hVinv : ∀ x:D,J (V.symm x)=U.symm (J x)) (x : H) :
    U x ∈ Set.range J ↔ x ∈ Set.range J := by
  constructor
  · rintro ⟨y,hy⟩
    refine ⟨V.symm y,?_⟩
    rw [hVinv,hy,ContinuousLinearEquiv.symm_apply_apply]
  · rintro ⟨y,rfl⟩
    exact ⟨V y,hV y⟩

/-- Conjugating a true diagonal graph equivalence by a physical
unitary and graph-domain transport gives the actual B_G graph
equivalence. The physical operator covariance on the core must supply
its equality to the differential; this lemma does not insert it. -/
def graph_conjugated_equiv_dot (A : D≃L[ℝ] H) (U : H≃L[ℝ] H)
    (V : D≃L[ℝ] D) : D≃L[ℝ] H :=
  (V.symm.trans A).trans U

omit [CompleteSpace D] in
theorem graph_conjugated_apply_dot (A : D≃L[ℝ] H) (U : H≃L[ℝ] H)
    (V : D≃L[ℝ] D) (x:D) :
    graph_conjugated_equiv_dot A U V x=U (A (V.symm x)) := rfl

omit [CompleteSpace D] in
theorem graph_conjugated_inverse_apply_dot (A : D≃L[ℝ] H) (U : H≃L[ℝ] H)
    (V : D≃L[ℝ] D) (v:H) :
    (graph_conjugated_equiv_dot A U V).symm v=V (A.symm (U.symm v)) := rfl

#print axioms graph_core_transport_extension_dot
#print axioms graph_core_transport_equiv_dot
#print axioms graph_core_transport_range_dot
#print axioms graph_conjugated_apply_dot
#print axioms graph_conjugated_inverse_apply_dot

end Wigner.SupplementPV

