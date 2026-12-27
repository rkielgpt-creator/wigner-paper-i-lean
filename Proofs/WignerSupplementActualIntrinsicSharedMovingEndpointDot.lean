module
public import WignerSupplementActualIntrinsicStreetPhysicalReserveSpeedDot
public import WignerSupplementActualCompactAnalyticGroupWordEndpointCollarDot
public import WignerSupplementGeneralStreetLocalCompactGeometryDot

@[expose] public section

/-! The genuine shared insertion derivative on an arbitrary
real physical parameter space, with the synthesis of a proper
generated tangent subspace. This is the arbitrary-direction
version of the already established actual one-axis insertion
receiver, with no ambient invertibility requirement. The true
compact endpoint chart is extended globally C¹ by the existing
compact extension, and its genuine inverse is the decoder. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter Metric
open scoped Topology ContDiff

variable {G E H X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Actual time/space insertion derivatives using the same
proper tangent synthesis. Directions need not be a basis of
the ambient chart or even span the physical parameter space. -/
theorem intrinsicActualSharedInsert_differentials_dot
    {G E H X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (C : PaperLocalAnalyticGroupChartDot G E) {I : Type*}
    (S : H→L[ℝ]E) (h : ℝ→G) (W : X→G)
    (s : ℝ) (x : X) (u : H) (v : I→X) (cols : I→H)
    (hIns : DifferentiableAt ℝ (oneParamActualInsertChartDot C (h s) (W x)) 0)
    (hc : ContinuousAt h s) (hWc : ContinuousAt W x)
    (hQ : DifferentiableAt ℝ (fun y=>C.chart (h s*W y)) x)
    (hLeft : HasDerivAt (fun z : ℝ=>C.chart ((h s)⁻¹*h (s+z))) (S u) 0)
    (hRight : ∀ i,HasDerivAt (fun z : ℝ=>C.chart (W (x+z•v i)*(W x)⁻¹)) (S (cols i)) 0) :
    let V := (fderiv ℝ (oneParamActualInsertChartDot C (h s) (W x)) 0).comp S
    HasDerivAt (fun y : ℝ=>C.chart (h y*W x)) (V u) s ∧
      ∀ i,fderiv ℝ (fun y=>C.chart (h s*W y)) x (v i)=V (cols i) := by
  let V := (fderiv ℝ (oneParamActualInsertChartDot C (h s) (W x)) 0).comp S
  let Q := fun (a : ℝ) (y : X)=>C.chart (h a*W y)
  let K := fun z : ℝ=>(h s)⁻¹*h (s+z)
  have hK₀ : K 0=1 := by simp [K]
  have hs : ContinuousAt (fun z : ℝ=>s+z) 0 := continuousAt_const.add continuousAt_id
  have hc' : ContinuousAt h (s+0) := by simpa only [add_zero] using hc
  have hKc : ContinuousAt K 0 := continuousAt_const.mul (hc'.comp hs)
  have hL := oneParamActualInsertIncrement_hasDerivAt_dot C (h s) (W x) K (S u) hIns hK₀ hKc hLeft
  have hEqL : (fun z : ℝ=>C.chart ((h s*K z)*W x))=fun z=>Q (s+z) x := by
    funext z
    congr 1
    dsimp only [K,Q]
    group
  rw [hEqL] at hL
  have hShift : HasDerivAt (fun y : ℝ=>y-s) 1 s := (hasDerivAt_id s).sub_const s
  have hLs := hL.scomp_of_eq s hShift (by simp)
  have hEq : ((fun z : ℝ=>Q (s+z) x)∘(fun y : ℝ=>y-s))=fun y=>Q y x := by
    funext y
    change Q (s+(y-s)) x=Q y x
    rw [add_comm s (y-s),sub_add_cancel]
  have hTime : HasDerivAt (fun y=>Q y x) (V u) s := by
    simpa only [hEq,one_smul,V,ContinuousLinearMap.comp_apply] using hLs
  refine ⟨hTime,?_⟩
  intro i
  let Y := fun z : ℝ=>x+z•v i
  let Kx := fun z : ℝ=>W (Y z)*(W x)⁻¹
  have hY₀ : Y 0=x := by simp [Y]
  have hY : HasDerivAt Y (v i) 0 := by
    simpa only [Y,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (v i)).const_add x
  have hKx₀ : Kx 0=1 := by simp [Kx,hY₀]
  have hW' : ContinuousAt W (Y 0) := by rw [hY₀]; exact hWc
  have hKxc : ContinuousAt Kx 0 := (hW'.comp hY.continuousAt).mul continuousAt_const
  have hR := oneParamActualInsertIncrement_hasDerivAt_dot C (h s) (W x) Kx (S (cols i))
    hIns hKx₀ hKxc (hRight i)
  have hrEq : (fun z : ℝ=>C.chart ((h s*Kx z)*W x))=fun z=>Q s (Y z) := by
    funext z
    congr 1
    dsimp only [Kx,Q]
    group
  rw [hrEq] at hR
  have hD : HasFDerivAt (Q s) (fderiv ℝ (Q s) x) x := hQ.hasFDerivAt
  have hD' := hD.comp_hasDerivAt_of_eq 0 hY hY₀.symm
  exact hD'.unique hR

def intrinsicMovingCompactDomainDot (X : Type*) [NormedAddCommGroup X] : Set (ℝ×X) :=
  Icc (0:ℝ) 1 ×ˢ closedBall (0:X) 3

def intrinsicMovingOpenDomainDot (X : Type*) [NormedAddCommGroup X] : Set (ℝ×X) :=
  Ioo (-2:ℝ) 2 ×ˢ ball (0:X) 4

theorem intrinsicMovingDomain_collar_dot {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [FiniteDimensional ℝ X] :
    IsCompact (intrinsicMovingCompactDomainDot X) ∧
      IsOpen (intrinsicMovingOpenDomainDot X) ∧
      intrinsicMovingCompactDomainDot X⊆intrinsicMovingOpenDomainDot X := by
  refine ⟨isCompact_Icc.prod (isCompact_closedBall _ _),isOpen_Ioo.prod isOpen_ball,?_⟩
  intro z hz
  change z.1∈Icc (0:ℝ) 1 ∧ z.2∈closedBall (0:X) 3 at hz
  refine ⟨⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩,?_⟩
  exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz.2).trans_lt (by norm_num))

/-- Actual global C¹ realization of an actual moving endpoint.
The hypotheses are exactly the genuine local endpoint collar
and true normalized left and right increment derivatives.
The decoder remains the actual chart inverse on the same
compact physical image, and the common derivative V is the
true insertion differential after tangent synthesis. -/
theorem intrinsicActualMovingEndpoint_geometry_dot {I : Type*}
    (S : H→L[ℝ]E) (h : ℝ→G) (W : X→G) (u : ℝ→H)
    (v : I→X) (cols : X→I→H)
    (hc : Continuous h) (hW : Continuous W)
    (hLocal : ∀ z∈intrinsicMovingOpenDomainDot X,
      OneParamActualEndpointPairAtDot C (fun y : ℝ×X=>h y.1) (fun y=>W y.2) z)
    (hLeft : ∀ s∈Icc (0:ℝ) 1,
      HasDerivAt (fun z : ℝ=>C.chart ((h s)⁻¹*h (s+z))) (S (u s)) 0)
    (hRight : ∀ x∈closedBall (0:X) 3,∀ i,
      HasDerivAt (fun z : ℝ=>C.chart (W (x+z•v i)*(W x)⁻¹)) (S (cols x i)) 0) :
    let V := fun s x=>(fderiv ℝ (oneParamActualInsertChartDot C (h s) (W x)) 0).comp S
    let K := intrinsicMovingCompactDomainDot X
    ∃ Q : ℝ→X→E,ContDiff ℝ 1 (Function.uncurry Q) ∧
      IsCompact ((Function.uncurry Q) '' K) ∧
      ContinuousOn C.chart.symm ((Function.uncurry Q) '' K) ∧
      (∀ z∈K,C.chart.symm (Q z.1 z.2)=h z.1*W z.2) ∧
      ∀ s∈Icc (0:ℝ) 1,∀ x∈closedBall (0:X) 3,
        HasDerivAt (fun y=>Q y x) (V s x (u s)) s ∧
        ∀ i,fderiv ℝ (Q s) x (v i)=V s x (cols x i) := by
  let V := fun s x=>(fderiv ℝ (oneParamActualInsertChartDot C (h s) (W x)) 0).comp S
  let K := intrinsicMovingCompactDomainDot X
  let U := intrinsicMovingOpenDomainDot X
  let f := fun z : ℝ×X=>h z.1*W z.2
  let Q₀ := fun z : ℝ×X=>C.chart (f z)
  have hK := intrinsicMovingDomain_collar_dot (X:=X)
  have hf : Continuous f := (hc.comp continuous_fst).mul (hW.comp continuous_snd)
  obtain ⟨Q',hQ',hGerm,_,hComp,_,hDec,hDecode⟩ :=
    oneParamActualChart_compact_endpoint_extension_dot C K U hK.1 hK.2.1 hK.2.2 f
      hf.continuousOn (fun z hz=>(hLocal z (hK.2.2 hz)).source_product)
      (fun z hz=>(hLocal z hz).analytic_product)
  let Q := fun s x=>Q' (s,x)
  refine ⟨Q,hQ',hComp,hDec,hDecode,?_⟩
  intro s hs x hx
  have hz : (s,x)∈K := ⟨hs,hx⟩
  have hLoc := hLocal (s,x) (hK.2.2 hz)
  have hQx : DifferentiableAt ℝ (fun y=>C.chart (h s*W y)) x :=
    (hLoc.analytic_product.comp (analyticAt_const.prod analyticAt_id)).differentiableAt
  obtain ⟨hTime,hSpace⟩ := intrinsicActualSharedInsert_differentials_dot C S h W s x (u s) v (cols x)
    hLoc.insertion_analytic.differentiableAt hc.continuousAt hW.continuousAt hQx (hLeft s hs) (hRight x hx)
  have hTs : Tendsto (fun y : ℝ=>(y,x)) (𝓝 s) (𝓝 (s,x)) :=
    (show AnalyticAt ℝ (fun y : ℝ=>(y,x)) s from analyticAt_id.prod analyticAt_const).continuousAt.tendsto
  have hTx : Tendsto (fun y : X=>(s,y)) (𝓝 x) (𝓝 (s,x)) :=
    (show AnalyticAt ℝ (fun y : X=>(s,y)) x from analyticAt_const.prod analyticAt_id).continuousAt.tendsto
  have heTime : (fun y=>Q y x)=ᶠ[𝓝 s] (fun y=>C.chart (h y*W x)) :=
    (hGerm (s,x) hz).comp_tendsto hTs
  have heSpace : Q s=ᶠ[𝓝 x] (fun y=>C.chart (h s*W y)) :=
    (hGerm (s,x) hz).comp_tendsto hTx
  refine ⟨hTime.congr_of_eventuallyEq heTime,?_⟩
  intro i
  rw [heSpace.fderiv_eq]
  exact hSpace i

#print axioms intrinsicActualSharedInsert_differentials_dot
#print axioms intrinsicMovingDomain_collar_dot
#print axioms intrinsicActualMovingEndpoint_geometry_dot
end Wigner.Supplement51.Parametric
