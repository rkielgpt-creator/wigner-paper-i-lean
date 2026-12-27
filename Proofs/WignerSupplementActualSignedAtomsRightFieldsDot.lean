module
public import WignerSupplementActualNormalizedInverseAdjointDot
public import WignerSupplementActualPureTaylorSampleDataDot

@[expose] public section

/-! Actual signed pure atoms of the generated matrix group,
with the right-log convention needed by the moving TV
receiver. Inverse letters are actual matrix inverse curves,
not parameter reflection. Both actual normalized right
adjoints and right-log velocities have uniform finite order
bounds on a common smaller interval, with true group and
Lie-subspace identities. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV.AnalyticWordControlDot Matrix Ring Filter Set
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

def paperMatrixRightBodyDot {d : ℕ} (Z : ℝ→Mat d) (t : ℝ) : Mat d :=
  deriv Z t*(Z t)⁻¹

def paperSignedPureCurveDot {d : ℕ} (Z : ℝ→Mat d) (forward : Bool) : ℝ→Mat d :=
  if forward then Z else fun t=>(Z t)⁻¹

def paperActualBasisRightAdjointDot {d m : ℕ} (G : LieSubalgebra ℝ (Mat d))
    (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G) (z : Mat d) :
    (Fin m→ℝ)→L[ℝ] (Fin m→ℝ) :=
  paperBasisAdjointTransportCLMDot G b q (ContinuousLinearMap.mulLeftRight ℝ (Mat d) z z⁻¹)

@[simp] theorem paperActualBasisRightAdjoint_apply_dot {d m : ℕ}
    (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (z : Mat d) (a : Fin m→ℝ) :
    paperActualBasisRightAdjointDot G b q z a =
      paperBasisAmbientCoordinateDot G b q
        (z*paperBasisAmbientEmbeddingDot G b a*z⁻¹) := by
  simp only [paperActualBasisRightAdjointDot,paperBasisAdjointTransport_apply_dot,
    ContinuousLinearMap.mulLeftRight_apply]

/-- Exact right-log and actual inverse identities. -/
theorem paperMatrixRightBody_eq_conj_left_dot {d : ℕ} (Z : ℝ→Mat d) (t : ℝ) (hU : IsUnit (Z t)) :
    paperMatrixRightBodyDot Z t=Z t*paperMatrixLeftBodyDot Z t*(Z t)⁻¹ := by
  unfold paperMatrixRightBodyDot paperMatrixLeftBodyDot
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  rw [←mul_assoc,Matrix.mul_nonsing_inv _ hd,Matrix.one_mul]

theorem paperMatrixRightBody_inverse_dot {d : ℕ} (Z : ℝ→Mat d) (t : ℝ)
    (hZ : DifferentiableAt ℝ Z t) (hU : IsUnit (Z t)) :
    paperMatrixRightBodyDot (fun s=>(Z s)⁻¹) t= -paperMatrixLeftBodyDot Z t := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  have h := inv_deriv hZ.hasDerivAt hU
  unfold paperMatrixRightBodyDot paperMatrixLeftBodyDot
  rw [h.deriv,Matrix.nonsing_inv_nonsing_inv _ hd,neg_mul]
  congr 1
  calc
    _ = ((Z t)⁻¹*deriv Z t)*((Z t)⁻¹*Z t) := by noncomm_ring
    _ = _ := by rw [Matrix.nonsing_inv_mul _ hd,mul_one]

theorem paperMatrixInverse_analyticAt_unit_dot {d : ℕ} (Z : ℝ→Mat d) (t : ℝ)
    (hZ : AnalyticAt ℝ Z t) (hU : IsUnit (Z t)) :
    AnalyticAt ℝ (fun s=>(Z s)⁻¹) t := by
  have hi : AnalyticAt ℝ Ring.inverse (Z t) := by
    simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) hU.unit)
  simpa only [Function.comp_def,Matrix.nonsing_inv_eq_ringInverse] using hi.comp hZ

variable {d m : ℕ} (G : LieSubalgebra ℝ (Mat d)) (b : Module.Basis (Fin m) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (hq : ∀ v : G,q (v:Mat d)=v)

include hq in
theorem paperActualBasisRightAdjoint_eq_inverse_dot (Z : ℝ→Mat d) (t : ℝ)
    (hU : IsUnit (Z t)) (hAd : ∀ v∈G,paperMatrixAdjointDot Z t v∈G)
    (hA : IsUnit (paperActualBasisAdjointDot G b q Z t)) :
    paperActualBasisRightAdjointDot G b q (Z t) =
      Ring.inverse (paperActualBasisAdjointDot G b q Z t) := by
  ext a i
  rw [paperActualBasisRightAdjoint_apply_dot]
  have hm : paperBasisAmbientEmbeddingDot G b a∈G := (b.equivFun.symm a).property
  rw [(paperActualBasisAdjoint_inverse_conj_dot G b q hq Z t hU hAd hA _ hm).2,
    paperBasisCoordinate_embedding_dot G b q hq]

theorem paperActualBasisRightAdjoint_inverse_atom_dot (Z : ℝ→Mat d) (t : ℝ) (hU : IsUnit (Z t)) :
    paperActualBasisRightAdjointDot G b q (Z t)⁻¹ = paperActualBasisAdjointDot G b q Z t := by
  have hd := (Matrix.isUnit_iff_isUnit_det _).mp hU
  ext a i
  simp only [paperActualBasisRightAdjoint_apply_dot,paperActualBasisAdjointDot,
    paperBasisAdjointTransport_apply_dot,paperMatrixAdjoint_apply_dot,Matrix.nonsing_inv_nonsing_inv _ hd]

include hq in
theorem paperActualBasisRightBody_eq_inverse_action_dot (Z : ℝ→Mat d) (t : ℝ)
    (hU : IsUnit (Z t)) (hAd : ∀ v∈G,paperMatrixAdjointDot Z t v∈G)
    (hA : IsUnit (paperActualBasisAdjointDot G b q Z t)) (hD : paperMatrixLeftBodyDot Z t∈G) :
    paperMatrixRightBodyDot Z t∈G ∧
    paperBasisAmbientCoordinateDot G b q (paperMatrixRightBodyDot Z t) =
      Ring.inverse (paperActualBasisAdjointDot G b q Z t)
        (paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot Z t)) := by
  rw [paperMatrixRightBody_eq_conj_left_dot _ _ hU]
  exact paperActualBasisAdjoint_inverse_conj_dot G b q hq Z t hU hAd hA _ hD

/-- Actual signed atom data for right-log word products.
The family label includes the original pure curve and
actual selected basis. For a given p, both signs share that
same basis and true underlying generated Lie algebra. -/
structure PaperActualSignedAtomDataDot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P×Bool→Module.Basis (Fin m) ℝ G)
    (q : Mat d→ₗ[ℝ] G) (Z : P×Bool→ℝ→Mat d) (I : Set ℝ) : Prop where
  origin : ∀ p,Z p 0=1
  localData : ∀ p t,t∈I → AnalyticAt ℝ (Z p) t ∧ IsUnit (Z p t)
  rightBodyMem : ∀ p t,t∈I → paperMatrixRightBodyDot (Z p) t∈G
  rightPreserve : ∀ p t,t∈I → ∀ v∈G,Z p t*v*(Z p t)⁻¹∈G
  rightBodyBound : paperUniformDerivativeBoundDot
    (fun p t => paperBasisAmbientCoordinateDot G (b p) q (paperMatrixRightBodyDot (Z p) t)) I
  rightAdjointBound : paperUniformDerivativeBoundDot
    (fun p t => paperActualBasisRightAdjointDot G (b p) q (Z p t)) I

/-- Exact common small interval and all finite derivative
bounds of actual signed atoms from actual pure data. -/
theorem paperActualBasisPureData_signedAtoms_dot {d m : ℕ} {P : Type*}
    (G : LieSubalgebra ℝ (Mat d)) (b : P→Module.Basis (Fin m) ℝ G) (q : Mat d→ₗ[ℝ] G)
    (hq : ∀ v : G,q (v:Mat d)=v) (Z : P→ℝ→Mat d) (T : ℝ) (hT : 0<T)
    (hData : PaperActualBasisPureDataDot G b q Z (Ioo (-T) T)) :
    ∃ r : ℝ, 0<r ∧ r≤T/2 ∧ PaperActualSignedAtomDataDot G
      (fun p=>b p.1) q (fun p=>paperSignedPureCurveDot (Z p.1) p.2) (Ioo (-r) r) := by
  let A := fun p=>paperActualBasisAdjointDot G (b p) q (Z p)
  let B := fun p t=>Ring.inverse (A p t)
  let ℓ := fun p t=>paperBasisAmbientCoordinateDot G (b p) q (paperMatrixLeftBodyDot (Z p) t)
  have hAa (p : P) (t : ℝ) (ht : t∈Ioo (-T) T) : AnalyticAt ℝ (A p) t :=
    paperActualBasisAdjoint_analyticAt_unit_dot G (b p) q (Z p) t
      (hData.localData p t ht).1 (hData.localData p t ht).2.1
  have hA₀ (p : P) : A p 0=1 := paperActualBasisAdjoint_zero_dot G (b p) q hq _ (hData.origin p)
  obtain ⟨D,hD,hDJ⟩ := hData.adjointBound 1
  have hDeriv : ∀ p t,t∈Ioo (-T) T → ‖deriv (A p) t‖≤D := by
    intro p t ht
    simpa only [iteratedDeriv_succ,iteratedDeriv_zero] using hDJ p t ht
  obtain ⟨r,M,hr,hrT,hM,hInv⟩ := paperUniformNearIdentity_inverse_dot A T hT hA₀ hAa ⟨D,hD,hDeriv⟩
  let I := Ioo (-r) r
  have hI : IsOpen I := isOpen_Ioo
  have hSub (t : ℝ) (ht : t∈I) : t∈Ioo (-T) T := ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hU (p : P) (t : ℝ) (ht : t∈I) : IsUnit (A p t) :=
    (hInv p t (abs_lt.mpr ht).le).1
  have hBu : paperUniformDerivativeBoundDot B I :=
    paperUniformActualInverse_derivatives_dot A I hI
      (fun p t ht=>hAa p t (hSub t ht)) hU
      (fun n=>by
        obtain ⟨V,hV,h⟩ := hData.adjointBound n
        exact ⟨V,hV,fun p t ht=>h p t (hSub t ht)⟩)
      ⟨M,hM,fun p t ht=>(hInv p t (abs_lt.mpr ht).le).2⟩
  have hBa (p : P) (t : ℝ) (ht : t∈I) : AnalyticAt ℝ (B p) t := by
    have hi : AnalyticAt ℝ Ring.inverse (A p t) := by
      simpa only [IsUnit.unit_spec] using (analyticAt_inverse (𝕜:=ℝ) (hU p t ht).unit)
    exact hi.comp (hAa p t (hSub t ht))
  have hℓa (p : P) (t : ℝ) (ht : t∈I) : AnalyticAt ℝ (ℓ p) t :=
    ((paperBasisAmbientCoordinateDot G (b p) q).analyticAt _).comp
      (paperMatrixLeftBody_analyticAt_unit_dot (Z p) t
        (hData.localData p t (hSub t ht)).1 (hData.localData p t (hSub t ht)).2.1)
  have hℓ : paperUniformDerivativeBoundDot ℓ I := by
    intro n
    obtain ⟨V,hV,h⟩ := hData.ordinaryBound n
    exact ⟨V,hV,fun p t ht=>h p t (hSub t ht)⟩
  let E := Fin m→ℝ
  let : IsBoundedSMul (E→L[ℝ] E) E :=
    IsBoundedSMul.of_norm_smul_le (fun A v=>A.le_opNorm v)
  let : IsScalarTower ℝ (E→L[ℝ] E) E := ⟨fun _ _ _=>rfl⟩
  have hR := paperUniformDerivativeBound_smul_dot B ℓ I
    (fun p t ht=>(hBa p t ht).contDiffAt) (fun p t ht=>(hℓa p t ht).contDiffAt) hBu hℓ
  let Q := fun p : P×Bool => paperSignedPureCurveDot (Z p.1) p.2
  refine ⟨r,hr,hrT,?_⟩
  constructor
  · intro p
    cases hs : p.2 <;> simp [paperSignedPureCurveDot,hData.origin]
  · intro p t ht
    have hl := hData.localData p.1 t (hSub t ht)
    have hInvU : IsUnit ((Z p.1 t)⁻¹) := by
      rw [Matrix.nonsing_inv_eq_ringInverse]
      exact hl.2.1.ringInverse
    cases hs : p.2
    · exact ⟨by simpa [Q,paperSignedPureCurveDot,hs] using
        paperMatrixInverse_analyticAt_unit_dot (Z p.1) t hl.1 hl.2.1,
        by simpa [Q,paperSignedPureCurveDot,hs] using hInvU⟩
    · simpa [Q,paperSignedPureCurveDot,hs] using And.intro hl.1 hl.2.1
  · intro p t ht
    have hl := hData.localData p.1 t (hSub t ht)
    cases hs : p.2
    · simp only [paperSignedPureCurveDot,Bool.false_eq_true,ite_false,
        paperMatrixRightBody_inverse_dot _ _ hl.1.differentiableAt hl.2.1]
      exact G.neg_mem hl.2.2
    · simpa [Q,paperSignedPureCurveDot,hs] using
        (paperActualBasisRightBody_eq_inverse_action_dot G (b p.1) q hq (Z p.1) t
          hl.2.1 (hData.preserve p.1 t (hSub t ht)) (hU p.1 t ht) hl.2.2).1
  · intro p t ht v hv
    have hl := hData.localData p.1 t (hSub t ht)
    cases hs : p.2
    · simp only [paperSignedPureCurveDot,Bool.false_eq_true,ite_false,
        Matrix.nonsing_inv_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hl.2.1)]
      exact hData.preserve p.1 t (hSub t ht) v hv
    · simpa [Q,paperSignedPureCurveDot,hs] using
        (paperActualBasisAdjoint_inverse_conj_dot G (b p.1) q hq (Z p.1) t
          hl.2.1 (hData.preserve p.1 t (hSub t ht)) (hU p.1 t ht) v hv).1
  · intro n
    obtain ⟨V,hV,hV'⟩ := hR n
    obtain ⟨W,hW,hW'⟩ := hℓ n
    refine ⟨V+W,add_nonneg hV hW,?_⟩
    intro p t ht
    have he₀ : (fun s=>paperBasisAmbientCoordinateDot G (b p.1) q
        (paperMatrixRightBodyDot (fun x=>(Z p.1 x)⁻¹) s)) =ᶠ[𝓝 t] (fun s=> -ℓ p.1 s) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have hl := hData.localData p.1 s (hSub s hs)
      rw [paperMatrixRightBody_inverse_dot _ _ hl.1.differentiableAt hl.2.1,map_neg]
    have he₁ : (fun s=>paperBasisAmbientCoordinateDot G (b p.1) q (paperMatrixRightBodyDot (Z p.1) s))
        =ᶠ[𝓝 t] (fun s=>B p.1 s • ℓ p.1 s) := by
      filter_upwards [hI.mem_nhds ht] with s hs
      have hl := hData.localData p.1 s (hSub s hs)
      exact (paperActualBasisRightBody_eq_inverse_action_dot G (b p.1) q hq (Z p.1) s hl.2.1
        (hData.preserve p.1 s (hSub s hs)) (hU p.1 s hs) hl.2.2).2
    cases hs : p.2
    · simp only [paperSignedPureCurveDot,hs,Bool.false_eq_true,ite_false,
        he₀.iteratedDeriv_eq n,iteratedDeriv_fun_neg,norm_neg]
      exact (hW' p.1 t ht).trans (le_add_of_nonneg_left hV)
    · simp only [paperSignedPureCurveDot,hs,ite_true,he₁.iteratedDeriv_eq n]
      exact (hV' p.1 t ht).trans (le_add_of_nonneg_right hW)
  · intro n
    obtain ⟨V,hV,hV'⟩ := hBu n
    obtain ⟨W,hW,hW'⟩ := hData.adjointBound n
    refine ⟨V+W,add_nonneg hV hW,?_⟩
    intro p t ht
    have he₀ : (fun s=>paperActualBasisRightAdjointDot G (b p.1) q (Z p.1 s)⁻¹) =ᶠ[𝓝 t] A p.1 := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact paperActualBasisRightAdjoint_inverse_atom_dot G (b p.1) q (Z p.1) s
        (hData.localData p.1 s (hSub s hs)).2.1
    have he₁ : (fun s=>paperActualBasisRightAdjointDot G (b p.1) q (Z p.1 s)) =ᶠ[𝓝 t] B p.1 := by
      filter_upwards [hI.mem_nhds ht] with s hs
      exact paperActualBasisRightAdjoint_eq_inverse_dot G (b p.1) q hq (Z p.1) s
        (hData.localData p.1 s (hSub s hs)).2.1 (hData.preserve p.1 s (hSub s hs)) (hU p.1 s hs)
    cases hs : p.2
    · simp only [paperSignedPureCurveDot,hs,Bool.false_eq_true,ite_false,he₀.iteratedDeriv_eq n]
      exact (hW' p.1 t (hSub t ht)).trans (le_add_of_nonneg_left hV)
    · simp only [paperSignedPureCurveDot,hs,ite_true,he₁.iteratedDeriv_eq n]
      exact (hV' p.1 t ht).trans (le_add_of_nonneg_right hW)

#print axioms paperActualBasisRightAdjoint_apply_dot
#print axioms paperMatrixRightBody_eq_conj_left_dot
#print axioms paperMatrixRightBody_inverse_dot
#print axioms paperMatrixInverse_analyticAt_unit_dot
#print axioms paperActualBasisRightAdjoint_eq_inverse_dot
#print axioms paperActualBasisRightAdjoint_inverse_atom_dot
#print axioms paperActualBasisRightBody_eq_inverse_action_dot
#print axioms paperActualBasisPureData_signedAtoms_dot
end Flandrin.Graph
