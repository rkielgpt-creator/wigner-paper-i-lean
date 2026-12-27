module
public import WignerSupplementActualIntrinsicNormalizedPureFieldsDot
public import WignerPaperISteinStreetActualSelectedPureWordCoordinateDot

@[expose] public section

/-! True normalized intrinsic inverse and forward adjoints in
one actual proper generated Lie algebra. The finite basis
coordinate transport cancels with its actual embedding ONLY
on the generated subspace. The actual intrinsic radial ODE
therefore transfers to the genuine normalized operator,
without any ambient inverse-frame estimate. Actual local
analyticity, actual two-sided inverse identity, and the exact
formal recurrence are proved for each literal selected curve. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter
open scoped Topology ContDiff BigOperators

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

structure IntrinsicGeneratedCurveDataDot (P : Submodule ℝ E) (Z : ℝ→G) : Prop where
  actual : PaperAnalyticGroupCurveDot C Z
  left : ∀ᶠ t : ℝ in 𝓝 0,intrinsicCurveLeftBodyDot C Z t∈P
  inverse : ∀ᶠ t : ℝ in 𝓝 0,∀ v : E,v∈P → intrinsicCurveInverseAdjointDot C Z t v∈P
  forward : ∀ᶠ t : ℝ in 𝓝 0,∀ v : E,v∈P → intrinsicCurveForwardAdjointDot C Z t v∈P

/-- Actual local data are stable under literal real scaling.
The left body uses the actual derivative chain rather than
an independently supplied formal scaling rule. -/
theorem intrinsicGeneratedCurveData_scale_dot (P : Submodule ℝ E) (Z : ℝ→G)
    (hZ : IntrinsicGeneratedCurveDataDot C P Z) (s : ℝ) :
    IntrinsicGeneratedCurveDataDot C P (fun t=>Z (s*t)) := by
  have hT : Tendsto (fun t : ℝ=>s*t) (𝓝 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ=>s*t) := continuous_const.mul continuous_id
    simpa only [mul_zero] using (hc.continuousAt (x:=0)).tendsto
  refine ⟨intrinsicAnalyticCurve_scale_dot C Z hZ.actual s,?_,?_,?_⟩
  · filter_upwards [hT.eventually hZ.left,
      intrinsicCurve_scaled_left_near_dot C Z hZ.actual s] with t ht hs
    rw [hs]
    exact P.smul_mem s ht
  · exact hT.eventually hZ.inverse
  · exact hT.eventually hZ.forward

/-- Literal Y² adjoints preserve the same subspace by true
actual group conjugation law, using actual differentiability
of conjugations of Y and its inverse near the identity. -/
theorem intrinsicGeneratedCurveData_square_dot (P : Submodule ℝ E) (Y : ℝ→G)
    (hY : IntrinsicGeneratedCurveDataDot C P Y)
    (hLeftSquare : ∀ᶠ t : ℝ in 𝓝 0,intrinsicCurveLeftBodyDot C (fun s=>Y s*Y s) t∈P) :
    IntrinsicGeneratedCurveDataDot C P (fun t=>Y t*Y t) := by
  refine ⟨intrinsicAnalyticCurve_square_dot C Y hY.actual,hLeftSquare,?_,?_⟩
  · filter_upwards [hY.inverse,intrinsicCurve_conjugation_near_dot C Y hY.actual] with t ht hc
    intro v hv
    change oneParamActualGroupAdDot C ((Y t*Y t)⁻¹) v∈P
    rw [mul_inv_rev,oneParamActualGroupAd_mul_dot C hc.2 hc.2,
      ContinuousLinearMap.comp_apply]
    exact ht _ (ht _ hv)
  · filter_upwards [hY.forward,intrinsicCurve_conjugation_near_dot C Y hY.actual] with t ht hc
    intro v hv
    change oneParamActualGroupAdDot C (Y t*Y t) v∈P
    rw [oneParamActualGroupAd_mul_dot C hc.1 hc.1,ContinuousLinearMap.comp_apply]
    exact ht _ (ht _ hv)

/-- Actual same generated subspace data for all three literal
curves. The square's left body comes from its own pure grade;
its adjoints are the actual product adjoints. -/
theorem intrinsicActualHalfAndPure_generatedData_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let P := (paperGeneratedPureLieDot (fun n=>W n 0) (fun n=>W 0 n)).toSubmodule
    IntrinsicGeneratedCurveDataDot C P X ∧
      IntrinsicGeneratedCurveDataDot C P Y ∧
      IntrinsicGeneratedCurveDataDot C P (fun t=>Y t*Y t) := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let P := (paperGeneratedPureLieDot (fun n=>W n 0) (fun n=>W 0 n)).toSubmodule
  have hD := intrinsicActualPureLeftBodies_near_mem_generated_dot C X Y hX hY
  have hA := intrinsicActualBothAdjoints_near_preserve_generated_dot C X Y hX hY
  have hx : IntrinsicGeneratedCurveDataDot C P X :=
    ⟨hX,hD.mono (fun _ h=>h.1),hA.mono (fun _ h v hv=>(h v hv).1),
      hA.mono (fun _ h v hv=>(h v hv).2.1)⟩
  have hy : IntrinsicGeneratedCurveDataDot C P Y :=
    ⟨hY,hD.mono (fun _ h=>h.2.1),hA.mono (fun _ h v hv=>(h v hv).2.2.1),
      hA.mono (fun _ h v hv=>(h v hv).2.2.2)⟩
  exact ⟨hx,hy,intrinsicGeneratedCurveData_square_dot C P Y hy (hD.mono (fun _ h=>h.2.2))⟩

def intrinsicBasisAmbientEmbeddingDot {m : ℕ} (P : Submodule ℝ E) (b : Module.Basis (Fin m) ℝ P) :
    (Fin m→ℝ)→L[ℝ]E :=
  (P.subtype.comp b.equivFun.symm.toLinearMap).toContinuousLinearMap

@[simp] theorem intrinsicBasisAmbientEmbedding_apply_dot {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
    (P : Submodule ℝ E) (b : Module.Basis (Fin m) ℝ P) (a : Fin m→ℝ) :
    intrinsicBasisAmbientEmbeddingDot P b a=(b.equivFun.symm a:E) := rfl

theorem intrinsicBasisCoordinate_embedding_dot {m : ℕ}
    (P : Submodule ℝ E) (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (hq : ∀ z : P,q (z:E)=z) (a : Fin m→ℝ) :
    intrinsicBasisAmbientCoordinateDot b q (intrinsicBasisAmbientEmbeddingDot P b a)=a := by
  rw [intrinsicBasisAmbientCoordinate_apply_dot,intrinsicBasisAmbientEmbedding_apply_dot,hq,
    LinearEquiv.apply_symm_apply]

theorem intrinsicBasisEmbedding_coordinate_of_mem_dot {m : ℕ}
    (P : Submodule ℝ E) (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
    (hq : ∀ z : P,q (z:E)=z) (v : E) (hv : v∈P) :
    intrinsicBasisAmbientEmbeddingDot P b (intrinsicBasisAmbientCoordinateDot b q v)=v := by
  let w : P := ⟨v,hv⟩
  change intrinsicBasisAmbientEmbeddingDot P b (intrinsicBasisAmbientCoordinateDot b q (w:E))=(w:E)
  rw [intrinsicBasisAmbientCoordinate_apply_dot,intrinsicBasisAmbientEmbedding_apply_dot,hq,
    LinearEquiv.symm_apply_apply]

/-- Exact intrinsic bracket transport on true generated tangent
vectors. This is the genuine bracket of the same finite basis,
not a bracket on an abstract limiting coefficient array. -/
theorem intrinsicBasisCoordinate_bracket_intertwines_dot {m : ℕ} :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    ∀ (P : LieSubalgebra ℝ E) (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P),
      (∀ z : P,q (z:E)=z)→∀ z v : E,z∈P→v∈P→
      intrinsicBasisAmbientCoordinateDot b q (oneParamActualChartBracketDot C z v)=
        paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
          (intrinsicBasisAmbientCoordinateDot b q z) (intrinsicBasisAmbientCoordinateDot b q v) := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  intro P b q hq z v hz hv
  let zP : P := ⟨z,hz⟩
  let vP : P := ⟨v,hv⟩
  change b.equivFun (q ((⁅zP,vP⁆ : P):E))=
    paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
      (b.equivFun (q (zP:E))) (b.equivFun (q (vP:E)))
  simp only [hq,paperActualNormalizedBracket_basis_eq_dot,LinearEquiv.symm_apply_apply]

def intrinsicBasisAdjointTransportCLMDot {m : ℕ} (P : Submodule ℝ E)
    (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) :
    (E→L[ℝ]E)→L[ℝ]((Fin m→ℝ)→L[ℝ](Fin m→ℝ)) :=
  (ContinuousLinearMap.compL ℝ (Fin m→ℝ) E (Fin m→ℝ)
    (intrinsicBasisAmbientCoordinateDot b q)).comp
    ((ContinuousLinearMap.compL ℝ (Fin m→ℝ) E E).flip
      (intrinsicBasisAmbientEmbeddingDot P b))

@[simp] theorem intrinsicBasisAdjointTransport_apply_dot {m : ℕ} (P : Submodule ℝ E)
    (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (A : E→L[ℝ]E) (v : Fin m→ℝ) :
    intrinsicBasisAdjointTransportCLMDot P b q A v=
      intrinsicBasisAmbientCoordinateDot b q (A (intrinsicBasisAmbientEmbeddingDot P b v)) := rfl

def intrinsicActualBasisInverseAdjointDot {m : ℕ} (P : Submodule ℝ E)
    (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (Z : ℝ→G) (t : ℝ) :
    (Fin m→ℝ)→L[ℝ](Fin m→ℝ) :=
  intrinsicBasisAdjointTransportCLMDot P b q (intrinsicCurveInverseAdjointDot C Z t)

def intrinsicActualBasisForwardAdjointDot {m : ℕ} (P : Submodule ℝ E)
    (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (Z : ℝ→G) (t : ℝ) :
    (Fin m→ℝ)→L[ℝ](Fin m→ℝ) :=
  intrinsicBasisAdjointTransportCLMDot P b q (intrinsicCurveForwardAdjointDot C Z t)

theorem intrinsicActualBasisAdjoints_analytic_dot {m : ℕ} (P : Submodule ℝ E)
    (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (Z : ℝ→G)
    (hZ : PaperAnalyticGroupCurveDot C Z) :
    AnalyticAt ℝ (intrinsicActualBasisInverseAdjointDot C P b q Z) 0 ∧
      AnalyticAt ℝ (intrinsicActualBasisForwardAdjointDot C P b q Z) 0 :=
  ⟨((intrinsicBasisAdjointTransportCLMDot P b q).analyticAt (intrinsicCurveInverseAdjointDot C Z 0)).comp
      (intrinsicCurve_adjoint_analytic_dot C Z hZ).2,
    ((intrinsicBasisAdjointTransportCLMDot P b q).analyticAt (intrinsicCurveForwardAdjointDot C Z 0)).comp
      (intrinsicCurve_adjoint_analytic_dot C Z hZ).1⟩

theorem intrinsicActualBasisInverseAdjoint_zero_dot {m : ℕ} (P : Submodule ℝ E)
    (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    (Z : ℝ→G) (hZ : PaperAnalyticGroupCurveDot C Z) :
    intrinsicActualBasisInverseAdjointDot C P b q Z 0=1 := by
  apply ContinuousLinearMap.ext
  intro v
  rw [intrinsicActualBasisInverseAdjointDot,intrinsicCurveInverseAdjointDot,hZ.identity,inv_one,
    oneParamActualGroupAd_one_dot C,intrinsicBasisAdjointTransport_apply_dot,
    ContinuousLinearMap.id_apply,intrinsicBasisCoordinate_embedding_dot P b q hq]
  rfl

/-- Exact true two-sided inverse identity in restricted
coordinates; actual ambient products and actual preservation of
the generated subspace are used, not a formal inverse. -/
theorem intrinsicActualBasisAdjoints_inverse_near_dot {m : ℕ} (P : Submodule ℝ E)
    (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E)=z)
    (Z : ℝ→G) (hZ : IntrinsicGeneratedCurveDataDot C P Z) :
    ∀ᶠ t : ℝ in 𝓝 0,
      intrinsicActualBasisInverseAdjointDot C P b q Z t*
        intrinsicActualBasisForwardAdjointDot C P b q Z t=1 ∧
      intrinsicActualBasisForwardAdjointDot C P b q Z t*
        intrinsicActualBasisInverseAdjointDot C P b q Z t=1 := by
  filter_upwards [hZ.inverse,hZ.forward,intrinsicCurve_conjugation_near_dot C Z hZ.actual] with t hai hfa hc
  let A := intrinsicCurveInverseAdjointDot C Z t
  let F := intrinsicCurveForwardAdjointDot C Z t
  have hAF : A*F=1 := by
    simpa only [A,F,intrinsicCurveInverseAdjointDot,intrinsicCurveForwardAdjointDot,
      ContinuousLinearMap.mul_def] using! oneParamActualGroupAd_inv_left_dot C hc.1 hc.2
  have hFA : F*A=1 := by
    have hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((Z t)⁻¹)⁻¹) 0 := by
      simpa only [inv_inv] using hc.1
    simpa only [A,F,intrinsicCurveInverseAdjointDot,intrinsicCurveForwardAdjointDot,
      inv_inv,ContinuousLinearMap.mul_def] using! oneParamActualGroupAd_inv_left_dot C hc.2 hi
  constructor
  · apply ContinuousLinearMap.ext
    intro a
    change intrinsicBasisAmbientCoordinateDot b q
      (A (intrinsicBasisAmbientEmbeddingDot P b
        (intrinsicBasisAmbientCoordinateDot b q (F (intrinsicBasisAmbientEmbeddingDot P b a)))))=a
    rw [intrinsicBasisEmbedding_coordinate_of_mem_dot P b q hq
      (F (intrinsicBasisAmbientEmbeddingDot P b a)) (hfa _ (b.equivFun.symm a).property)]
    have he := DFunLike.congr_fun hAF (intrinsicBasisAmbientEmbeddingDot P b a)
    change A (F (intrinsicBasisAmbientEmbeddingDot P b a))=intrinsicBasisAmbientEmbeddingDot P b a at he
    rw [he,intrinsicBasisCoordinate_embedding_dot P b q hq]
  · apply ContinuousLinearMap.ext
    intro a
    change intrinsicBasisAmbientCoordinateDot b q
      (F (intrinsicBasisAmbientEmbeddingDot P b
        (intrinsicBasisAmbientCoordinateDot b q (A (intrinsicBasisAmbientEmbeddingDot P b a)))))=a
    rw [intrinsicBasisEmbedding_coordinate_of_mem_dot P b q hq
      (A (intrinsicBasisAmbientEmbeddingDot P b a)) (hai _ (b.equivFun.symm a).property)]
    have he := DFunLike.congr_fun hFA (intrinsicBasisAmbientEmbeddingDot P b a)
    change F (A (intrinsicBasisAmbientEmbeddingDot P b a))=intrinsicBasisAmbientEmbeddingDot P b a at he
    rw [he,intrinsicBasisCoordinate_embedding_dot P b q hq]

/-- The exact actual normalized inverse adjoint radial ODE.
Transport of the actual derivative is continuous linear.
Intertwining is applied only to the actual preserved
subspace. -/
theorem intrinsicActualBasisInverseAdjoint_radialODE_dot {m : ℕ} :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    ∀ (P : LieSubalgebra ℝ E) (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P),
      (∀ z : P,q (z:E)=z)→∀ Z : ℝ→G,IntrinsicGeneratedCurveDataDot C P.toSubmodule Z →
      (fun t=>t • deriv (intrinsicActualBasisInverseAdjointDot C P.toSubmodule b q Z) t)
        =ᶠ[𝓝 0] (fun t=> -(paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
          (intrinsicActualBasisRadialBodyDot C b q Z t)*
          intrinsicActualBasisInverseAdjointDot C P.toSubmodule b q Z t)) := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  intro P b q hq Z hZ
  let T := intrinsicBasisAdjointTransportCLMDot P.toSubmodule b q
  let A := intrinsicCurveInverseAdjointDot C Z
  let An := intrinsicActualBasisInverseAdjointDot C P.toSubmodule b q Z
  let J := paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)
  have hAna := (intrinsicCurve_adjoint_analytic_dot C Z hZ.actual).2
  filter_upwards [hAna.eventually_analyticAt,hZ.left,hZ.inverse,
    intrinsicCurve_inverseAdjoint_radialODE_dot C Z hZ.actual] with t ht hL hA hODE
  have hd := (T.hasFDerivAt.comp_hasDerivAt t ht.differentiableAt.hasDerivAt).deriv
  change deriv An t=T (deriv A t) at hd
  have hm : intrinsicCurveRadialBodyDot C Z t∈P := P.toSubmodule.smul_mem t hL
  change t • deriv An t=-(J (intrinsicActualBasisRadialBodyDot C b q Z t)*An t)
  calc
    _ = T (t • deriv A t) := by rw [hd,map_smul]
    _ = T (-(oneParamActualChartBracketDot C (intrinsicCurveRadialBodyDot C Z t)*A t)) :=
      congrArg T hODE
    _ = _ := by
      rw [map_neg]
      congr 1
      apply ContinuousLinearMap.ext
      intro a
      change intrinsicBasisAmbientCoordinateDot b q
        (oneParamActualChartBracketDot C (intrinsicCurveRadialBodyDot C Z t)
          (A t (intrinsicBasisAmbientEmbeddingDot P.toSubmodule b a)))=
        J (intrinsicBasisAmbientCoordinateDot b q (intrinsicCurveRadialBodyDot C Z t))
          (intrinsicBasisAmbientCoordinateDot b q (A t (intrinsicBasisAmbientEmbeddingDot P.toSubmodule b a)))
      exact intrinsicBasisCoordinate_bracket_intertwines_dot C P b q hq _ _ hm
        (hA _ (b.equivFun.symm a).property)

/-- Formal ordinary recurrence extracted only from the true
actual normalized inverse adjoint differential identity. -/
theorem intrinsicActualBasisRadialFormalAdjoint_dot {m : ℕ} :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    ∀ (P : LieSubalgebra ℝ E) (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P),
      (∀ z : P,q (z:E)=z)→∀ Z : ℝ→G,IntrinsicGeneratedCurveDataDot C P.toSubmodule Z →
      FormalRadialAdjointDot
        (forgetContinuousBracketDot (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b)))
        (ordinaryTaylorCoeffDot (intrinsicActualBasisRadialBodyDot C b q Z))
        (fun n=>(ordinaryTaylorCoeffDot (intrinsicActualBasisInverseAdjointDot C P.toSubmodule b q Z) n).toLinearMap) := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  intro P b q hq Z hZ
  have hL : AnalyticAt ℝ (intrinsicActualBasisRadialBodyDot C b q Z) 0 :=
    ((intrinsicBasisAmbientCoordinateDot b q).analyticAt (intrinsicCurveRadialBodyDot C Z 0)).comp
      (intrinsicCurve_radialBody_analytic_dot C Z hZ.actual)
  have hA := (intrinsicActualBasisAdjoints_analytic_dot C P.toSubmodule b q Z hZ.actual).1
  exact formalRadialAdjoint_of_actual_ode_dot
    (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot b))
    (intrinsicActualBasisRadialBodyDot C b q Z)
    (intrinsicActualBasisInverseAdjointDot C P.toSubmodule b q Z)
    hL.contDiffAt hA.contDiffAt
    (by simp only [intrinsicActualBasisRadialBodyDot,intrinsicCurveRadialBodyDot,zero_smul,map_zero])
    (intrinsicActualBasisInverseAdjoint_zero_dot C P.toSubmodule b q hq Z hZ.actual)
    (intrinsicActualBasisInverseAdjoint_radialODE_dot C P b q hq Z hZ)

#print axioms intrinsicGeneratedCurveData_scale_dot
#print axioms intrinsicGeneratedCurveData_square_dot
#print axioms intrinsicActualHalfAndPure_generatedData_dot
#print axioms intrinsicBasisAmbientEmbedding_apply_dot
#print axioms intrinsicBasisCoordinate_embedding_dot
#print axioms intrinsicBasisEmbedding_coordinate_of_mem_dot
#print axioms intrinsicBasisCoordinate_bracket_intertwines_dot
#print axioms intrinsicBasisAdjointTransport_apply_dot
#print axioms intrinsicActualBasisAdjoints_analytic_dot
#print axioms intrinsicActualBasisInverseAdjoint_zero_dot
#print axioms intrinsicActualBasisAdjoints_inverse_near_dot
#print axioms intrinsicActualBasisInverseAdjoint_radialODE_dot
#print axioms intrinsicActualBasisRadialFormalAdjoint_dot
end Wigner.Supplement51.Parametric
