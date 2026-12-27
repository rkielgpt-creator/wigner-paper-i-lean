module

public import WignerSupplementActualIntrinsicTwoAxisPositiveReserveGroupLoopsDot
public import WignerSupplementActualIntrinsicNormalizedAdjointDot
public import WignerSupplementOneParameterActualIntrinsicSampleIdentityLoopDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter
open scoped Topology ContDiff Ring

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ}
  (P : Submodule ℝ E) (b : Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P)
  (hq : ∀ z : P,q (z:E)=z)
include hq

/-- An actual normalized inverse adjoint transports the true
inverse group conjugation on any generated tangent vector.
Only the true subspace membership is used to cancel the
coordinate and embedding. -/
theorem intrinsicActualBasisInverseAdjoint_intertwine_dot
    (Z : ℝ→G) (t : ℝ) (v : E) (hv : v∈P) :
    intrinsicBasisAmbientCoordinateDot b q (oneParamActualGroupAdDot C ((Z t)⁻¹) v)=
      intrinsicActualBasisInverseAdjointDot C P b q Z t (intrinsicBasisAmbientCoordinateDot b q v) := by
  rw [intrinsicActualBasisInverseAdjointDot,intrinsicBasisAdjointTransport_apply_dot,
    intrinsicBasisEmbedding_coordinate_of_mem_dot P b q hq v hv]; rfl

/-- The actual chronological inverse prefix of any finite mixed
pure-axis sample word has differentiable conjugation at the
identity. Its true adjoint preserves the generated subspace,
and in the same held coordinates it is exactly the existing
sampled finite orbit action, not a separate matrix product.
Every actual factor and preservation premise is local to the
genuine original pure fields. -/
theorem intrinsicSampledTwoAxisPrefix_adjoint_dot {N : ℕ}
    (Z : Bool→ℝ→G) (h : ℝ) (I : Set ℝ)
    (hConj : ∀ axis t,t∈I→
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((Z axis t)⁻¹)) 0)
    (hPres : ∀ axis t,t∈I→∀ v : E,v∈P→intrinsicCurveInverseAdjointDot C (Z axis) t v∈P)
    (w : List (PureAxisSampleDot N)) (hTimes : ∀ k∈w,sampledPureAxisTimeDot h k∈I) :
    let W := intrinsicSampledTwoAxisPrefixGroupDot Z h w
    let U := fun axis=>intrinsicActualBasisInverseAdjointDot C P b q (Z axis)
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C W) 0 ∧
    ∀ v : E,v∈P→
      oneParamActualGroupAdDot C W v∈P ∧
      intrinsicBasisAmbientCoordinateDot b q (oneParamActualGroupAdDot C W v)=
        linearOrbitApplyDot (w.map (fun k=>(U k.1 (sampledPureAxisTimeDot h k)).toLinearMap))
          (intrinsicBasisAmbientCoordinateDot b q v) := by
  let U := fun axis=>intrinsicActualBasisInverseAdjointDot C P b q (Z axis)
  induction w with
  | nil =>
    change DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (1:G)) 0 ∧ _
    refine ⟨oneParamActualGroupConjugation_one_differentiable_dot C,?_⟩
    intro v hv
    simpa only [intrinsicSampledTwoAxisPrefixGroupDot,List.prod_nil,oneParamActualGroupAd_one_dot,ContinuousLinearMap.id_apply,
      List.map_nil,List.foldr_nil,linearOrbitApplyDot] using (show v∈P ∧
        intrinsicBasisAmbientCoordinateDot b q v=intrinsicBasisAmbientCoordinateDot b q v from ⟨hv,rfl⟩)
  | cons k w ih =>
    let t := sampledPureAxisTimeDot h k
    let W := intrinsicSampledTwoAxisPrefixGroupDot Z h w
    have ht : t∈I := hTimes k List.mem_cons_self
    obtain ⟨hW,hWv⟩ := ih (fun j hj=>hTimes j (List.mem_cons_of_mem k hj))
    have hHead := hConj k.1 t ht
    change DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((Z k.1 t)⁻¹*W)) 0 ∧ _
    refine ⟨(oneParamActualGroupConjugation_mul_hasFDerivAt_dot C hHead hW).differentiableAt,?_⟩
    intro v hv
    obtain ⟨hvW,hvCoord⟩ := hWv v hv
    have eW : intrinsicSampledTwoAxisPrefixGroupDot Z h (k :: w) = (Z k.1 t)⁻¹ * W := rfl
    rw [eW]
    rw [oneParamActualGroupAd_mul_dot C hHead hW,ContinuousLinearMap.comp_apply]
    refine ⟨hPres k.1 t ht _ hvW,?_⟩
    rw [intrinsicActualBasisInverseAdjoint_intertwine_dot C P b q hq (Z k.1) t _ hvW,hvCoord]
    rfl

/-- The actual mixed two-axis sampled group loop has exactly
the genuine sampled radial orbit column as its intrinsic
tangent in the same held frame. Unlike an assumed derivative
of a represented word, it is obtained directly by conjugating
the actual left increment by its true ordered inverse prefix.
The affine time s+s u supplies the actual radial scalar s
once. The resulting ambient tangent lies in the true generated
subspace, and actual synthesis reconstructs it exactly.

This point theorem consumes actual local left-increment,
conjugation and subspace preservation statements for both
pure X and Y²; the uniform intrinsic pure-field provider
supplies them on the common collar. No field or sampled
rank is postulated in the eventual actual specialization. -/
theorem intrinsicActualSampledTwoAxisColumnLoop_hasDerivAt_dot {N : ℕ}
    (Z : Bool→ℝ→G) (r : ℝ) (hr : 0<r)
    (hZ : ∀ axis,PaperAnalyticGroupCurveDot C (Z axis))
    (hConj : ∀ axis t,t∈Ioo (-r) r→
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((Z axis t)⁻¹)) 0)
    (hPres : ∀ axis t,t∈Ioo (-r) r→∀ v : E,v∈P→
      intrinsicCurveInverseAdjointDot C (Z axis) t v∈P)
    (hLeft : ∀ axis t,t∈Ioo (-r) r→intrinsicCurveLeftBodyDot C (Z axis) t∈P)
    (hBody : ∀ axis t,t∈Ioo (-r) r→
      HasDerivAt (fun u : ℝ=>C.chart ((Z axis t)⁻¹*Z axis (t+u)))
        (intrinsicCurveLeftBodyDot C (Z axis) t) 0)
    (h : ℝ) (hh : 0<h) (hhr : h*((N+1:ℕ):ℝ)≤r/2)
    (k : PureAxisColumnDot m N) :
    let U := fun axis=>intrinsicActualBasisInverseAdjointDot C P b q (Z axis)
    let v := fun axis=>intrinsicActualBasisRadialBodyDot C b q (Z axis)
    let a := actualAxisSampleArrayDot (N:=N) U v h
    HasDerivAt (fun u : ℝ=>C.chart (intrinsicSampledTwoAxisColumnLoopDot Z h k u))
      (intrinsicBasisAmbientEmbeddingDot P b (sampledOrbitColumnDot a k)) 0 ∧
    HasDerivAt (fun u : ℝ=>intrinsicBasisAmbientCoordinateDot b q
      (C.chart (intrinsicSampledTwoAxisColumnLoopDot Z h k u))) (sampledOrbitColumnDot a k) 0 := by
  let U := fun axis=>intrinsicActualBasisInverseAdjointDot C P b q (Z axis)
  let v := fun axis=>intrinsicActualBasisRadialBodyDot C b q (Z axis)
  let a := actualAxisSampleArrayDot (N:=N) U v h
  let L := List.ofFn k.1.2
  let W := intrinsicSampledTwoAxisPrefixGroupDot Z h L
  let s := sampledPureAxisTimeDot h k.2
  let Z₀ := Z k.2.1
  let l := intrinsicCurveLeftBodyDot C Z₀ s
  have hs : s∈Ioo (-r) r := oneParamIntrinsicSampleTime_mem_dot hh.le hr hhr k.2
  obtain ⟨hW,hWv⟩ := intrinsicSampledTwoAxisPrefix_adjoint_dot C P b q hq Z h (Ioo (-r) r)
    hConj hPres L (fun j _=>oneParamIntrinsicSampleTime_mem_dot hh.le hr hhr j)
  let H := fun u : ℝ=>(Z₀ s)⁻¹*Z₀ (s+u)
  have hH₀ : H 0=1 := by simp [H]
  have hHc : ContinuousAt H 0 := by
    have hZc : ContinuousAt Z₀ (s+0) := (hZ k.2.1).continuous.continuousAt
    exact continuousAt_const.mul (hZc.comp (continuousAt_const.add continuousAt_id))
  have hD := oneParamActualConjugatedIncrement_hasDerivAt_dot C W H l hW hH₀ hHc
    (hBody k.2.1 s hs)
  have hScale : HasDerivAt (fun u : ℝ=>s*u) s 0 := by
    simpa only [id,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul s
  have hDL := hD.scomp_of_eq 0 hScale (by simp)
  have hEq : (fun u : ℝ=>C.chart ((W*H u)*W⁻¹))∘(fun u=>s*u)=
      fun u=>C.chart (intrinsicSampledTwoAxisColumnLoopDot Z h k u) := by
    funext u
    change C.chart ((W*((Z₀ s)⁻¹*Z₀ (s+s*u)))*W⁻¹)=_
    rw [intrinsicSampledTwoAxisColumnLoopDot]
    change C.chart ((W*((Z₀ s)⁻¹*Z₀ (s+s*u)))*W⁻¹)=
      C.chart (((W*(Z₀ s)⁻¹)*Z₀ (s+s*u))*W⁻¹)
    simp only [mul_assoc]
  rw [hEq] at hDL
  have hrad : s • l∈P := P.smul_mem s (hLeft k.2.1 s hs)
  obtain ⟨hMem,hCoord⟩ := hWv (s • l) hrad
  have hData : intrinsicBasisAmbientCoordinateDot b q (oneParamActualGroupAdDot C W (s • l))=
      sampledOrbitColumnDot a k := hCoord
  have hEmbed : intrinsicBasisAmbientEmbeddingDot P b (sampledOrbitColumnDot a k)=
      oneParamActualGroupAdDot C W (s • l) := by
    rw [←hData,intrinsicBasisEmbedding_coordinate_of_mem_dot P b q hq _ hMem]
  have hDL' : HasDerivAt (fun u : ℝ=>C.chart (intrinsicSampledTwoAxisColumnLoopDot Z h k u))
      (intrinsicBasisAmbientEmbeddingDot P b (sampledOrbitColumnDot a k)) 0 := by
    rw [hEmbed,map_smul]
    exact hDL
  refine ⟨hDL',?_⟩
  have hC := (intrinsicBasisAmbientCoordinateDot b q).hasFDerivAt.comp_hasDerivAt 0 hDL'
  change HasDerivAt (fun u : ℝ=>intrinsicBasisAmbientCoordinateDot b q
    (C.chart (intrinsicSampledTwoAxisColumnLoopDot Z h k u)))
      (intrinsicBasisAmbientCoordinateDot b q
        (intrinsicBasisAmbientEmbeddingDot P b (sampledOrbitColumnDot a k))) 0 at hC
  rwa [intrinsicBasisCoordinate_embedding_dot P b q hq] at hC

#print axioms intrinsicActualBasisInverseAdjoint_intertwine_dot
#print axioms intrinsicSampledTwoAxisPrefix_adjoint_dot
#print axioms intrinsicActualSampledTwoAxisColumnLoop_hasDerivAt_dot

end Wigner.Supplement51.Parametric
