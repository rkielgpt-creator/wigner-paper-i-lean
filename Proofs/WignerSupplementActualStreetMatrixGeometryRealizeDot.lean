module
public import WignerSupplementActualStreetPhysicalWordColumnsDot

@[expose] public section

/-! Actual physical geometry realization of the original signed
Street reserve comparison. The globally C¹ matrix motion is
obtained on the actual compact dilated parameter image and
pulled back by the true continuous linear coordinate dilation.
The decoder is continuous on the actual endpoint image only,
and its values are the literal original group elements and both
central shifts. No uniform ambient chart inverse is required. -/
noncomputable section
namespace Flandrin.Graph
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Matrix Metric Filter
open scoped Matrix.Norms.Operator Topology ContDiff
attribute [local instance 2000] LieRing.ofAssociativeRing
attribute [local instance 2000] LieAlgebra.ofAssociativeAlgebra

variable {d : ℕ} {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

theorem paperStreetActualGroupMul_continuous_dot {E : Type*} [TopologicalSpace E]
    {a c : E→GeneralStreetSpaceDot H} (ha : Continuous a) (hc : Continuous c) :
    Continuous (fun x=>generalStreetGroupMulDot (a x) (c x)) :=
  (ha.fst.mul hc.fst).prodMk (ha.snd.add hc.snd)

theorem paperStreetActualReserveMotion_continuous_dot (g : ℝ×ℝ→H) (hg : Continuous g)
    (r : ℝ) (i j : MaskIndex) (flip axis : Bool) (z : ReservedOtherParamDot) (t : ℝ) :
    Continuous (generalStreetActualReserveMotionDot g r i j flip axis z t) := by
  have hA : Continuous (fun s=>generalStreetReserveAtomDot g r i flip axis z.2 (s*t)) :=
    (generalStreetReserveAtom_continuous_dot g hg r i flip axis).comp
      (continuous_const.prodMk (continuous_id.mul continuous_const))
  unfold generalStreetActualReserveMotionDot generalStreetReserveMotionDot
  exact paperStreetActualGroupMul_continuous_dot continuous_const
    (paperStreetActualGroupMul_continuous_dot
      (paperStreetActualGroupMul_continuous_dot continuous_const hA) continuous_const)

/-- One actual scale comparison in either coordinate order,
provided its actual normalized signed letters have the true local
analytic/preservation fields (the contracted half-field theorem).
This concludes precisely the local geometry realize data with
all original canonical slot indices, before a harmless fixed
enumeration by Fin. -/
theorem paperStreetActualMatrix_realize_dot {d : ℕ} {H : Type*} [Group H]
    [TopologicalSpace H] [IsTopologicalGroup H] {n N : ℕ}
    (ρ : H→*Mat d) (hρ : Continuous ρ) (hInjective : Function.Injective ρ)
    (X Y : ℝ→H) (swap axis : Bool)
    (hg : Continuous (paperStreetActualProductCurveDot X Y swap))
    (r : ℝ) (hr : 0<r) (i j : MaskIndex) (flip : Bool)
    (z : ReservedOtherParamDot) (t : ℝ)
    (hz : z∈closedBall (0:ReservedOtherParamDot) 3) (ht : t∈closedBall (0:ℝ) 3)
    (G : LieSubalgebra ℝ (Mat (d+2))) (b : Module.Basis (Fin n) ℝ G)
    (q : Mat (d+2)→ₗ[ℝ] G) (hq : ∀ a : G,q (a:Mat (d+2))=a)
    (τ R M : ℝ) (hτ : 0<τ) (hR : 3*τ<R) (hM : 1≤M)
    (hData : PaperSignedLeftAtomBoundDot G (fun _ : Bool=>b) q
      (paperActualSelectedHalfCurveDot (paperStreetAugmentedFirstCurveDot ρ X swap)
        (paperStreetAugmentedHalfCurveDot ρ Y swap)
        (paperStreetCurveCoarseScaleDot r i j swap true/τ)
        (paperStreetCurveCoarseScaleDot r i j swap false/τ)) (Ioo (-R) R) M) :
    let Z : ReserveScalarIndexDot N→ℝ→Mat (d+2) :=
      paperStreetNormalizedMatrixLetterDot ρ X Y swap r
        (paperStreetCurveCoarseScaleDot r i j swap true)
        (paperStreetCurveCoarseScaleDot r i j swap false) τ i j flip
    let L := paperStreetScalarInnerWordDot N swap
    let K := closedBall (0:Fin N→GeneralStreetBlockParamDot) 3
    let W := paperStreetActualPhysicalWordMatrixDot G b q L Z τ
    (∀ k u,u∈Ioo (-R) R→AnalyticAt ℝ (Z k) u ∧ IsUnit (Z k u) ∧
      paperMatrixRightBodyDot (Z k) u∈G ∧ ∀ a∈G,Z k u*a*(Z k u)⁻¹∈G) →
    ∃ (Q : ℝ→(Fin N→GeneralStreetBlockParamDot)→Mat (d+2))
      (V : ℝ→(Fin N→GeneralStreetBlockParamDot)→(Fin n→ℝ)→L[ℝ] Mat (d+2))
      (u : ℝ→Fin n→ℝ) (decode : Mat (d+2)→GeneralStreetSpaceDot H),
      ContDiff ℝ 1 (Function.uncurry Q) ∧
      ContinuousOn decode (Q 0 '' K ∪ Q 1 '' K) ∧
      (∀ p∈K,decode (Q 0 p)=generalStreetGroupMulDot
        (generalStreetActualReserveMotionDot (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t 0)
        (generalStreetInnerWordDot (paperStreetActualProductCurveDot X Y swap) r i j flip N p)) ∧
      (∀ p∈K,decode (Q 1 p)=generalStreetGroupMulDot
        (generalStreetActualReserveMotionDot (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t 1)
        (generalStreetInnerWordDot (paperStreetActualProductCurveDot X Y swap) r i j flip N p)) ∧
      (∀ s∈Icc (0:ℝ) 1,∀ p∈K,HasDerivAt (fun a=>Q a p) (V s p (u s)) s) ∧
      (∀ s∈Icc (0:ℝ) 1,∀ p∈K,∀ k : ReserveScalarIndexDot N,
        fderiv ℝ (Q s) p (canonicalReserveDirectionDot N k)=V s p (W p *ᵥ Pi.single k 1)) ∧
      (∀ s∈Icc (0:ℝ) 1,‖u s‖≤(6*τ*M^13)*
        |generalStreetAxisScaleDot axis r i /
          max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)|) := by
  dsimp only
  intro hLocal
  let g := paperStreetActualProductCurveDot X Y swap
  let δc := paperStreetCurveCoarseScaleDot r i j swap true
  let ηc := paperStreetCurveCoarseScaleDot r i j swap false
  let Z : ReserveScalarIndexDot N→ℝ→Mat (d+2) :=
    paperStreetNormalizedMatrixLetterDot ρ X Y swap r δc ηc τ i j flip
  let L := paperStreetScalarInnerWordDot N swap
  let K : Set (Fin N→GeneralStreetBlockParamDot) := closedBall 0 3
  let C := paperStreetDilatedScalarCoordinatesDot N τ
  let K' := C '' K
  let h := fun s=>paperCentralAugmentedRepresentationDot ρ
    (generalStreetActualReserveMotionDot g r i j flip axis z t s)
  let U := {s : ℝ | AnalyticAt ℝ h s}
  let O : Set (ReserveScalarIndexDot N→ℝ) := ball 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hK' : IsCompact K' := hK.image C.continuous
  have hKO : K'⊆O := by
    rintro p ⟨x,hx,rfl⟩
    apply Metric.mem_ball.mpr
    rw [dist_zero_right]
    exact (paperStreetDilatedScalarCoordinates_norm_cube_dot hτ x hx).trans_lt hR
  have hU : IsOpen U := isOpen_iff_mem_nhds.mpr fun s hs=>
    (show AnalyticAt ℝ h s from hs).eventually_analyticAt
  have hSpeed := paperStreetActualReserveMotion_analytic_leftSpeed_dot ρ X Y swap axis r hr
    i j flip z t hz ht G b q hq τ R M hτ hR hM hData
  have hTime : Icc (0:ℝ) 1⊆U := fun s hs=>(hSpeed s hs).1
  have hArg (p : ReserveScalarIndexDot N→ℝ) (hp : p∈O) (k : ReserveScalarIndexDot N) :
      p k∈Ioo (-R) R := by
    apply abs_lt.mp
    rw [←Real.norm_eq_abs]
    exact (norm_le_pi_norm p k).trans_lt (by simpa only [O,Metric.mem_ball,dist_zero_right] using hp)
  obtain ⟨Q',hQ',hVal,hTimeDer,hParamDer⟩ :=
    paperActualMovingWord_globalC1_reconstruction_dot G b q hq L Z h K' hK' U O hU isOpen_ball
      hTime hKO (fun s hs=>hs)
      (fun p hp k _=>(hLocal k (p k) (hArg p hp k)).1)
      (fun s hs=>(hSpeed s hs).2.1) (fun s hs=>(hSpeed s hs).2.2.1)
      (fun p hp k _=>(hLocal k (p k) (hArg p (hKO hp) k)).2.1)
      (fun p hp k _=>(hLocal k (p k) (hArg p (hKO hp) k)).2.2.1)
      (fun p hp k _=>(hLocal k (p k) (hArg p (hKO hp) k)).2.2.2)
  let Q : ℝ→(Fin N→GeneralStreetBlockParamDot)→Mat (d+2) := fun s p=>Q' s (C p)
  let V := fun s p=>paperActualMovingWordReconstructionDot G b (h s) (paperActualMatrixWordDot L Z (C p))
  let u := fun s=>paperBasisAmbientCoordinateDot G b q (paperMatrixLeftBodyDot h s)
  have hContQ : ContDiff ℝ 1 (Function.uncurry Q) := by
    have hC : ContDiff ℝ 1 (fun p : ℝ×(Fin N→GeneralStreetBlockParamDot)=>(p.1,C p.2)) :=
      contDiff_fst.prodMk (C.contDiff.comp contDiff_snd)
    exact hQ'.comp hC
  let A : ℝ×(Fin N→GeneralStreetBlockParamDot)→GeneralStreetSpaceDot H :=
    fun x=>generalStreetGroupMulDot
      (generalStreetActualReserveMotionDot g r i j flip axis z t x.1)
      (generalStreetInnerWordDot g r i j flip N x.2)
  have hA : Continuous A :=
    paperStreetActualGroupMul_continuous_dot
      ((paperStreetActualReserveMotion_continuous_dot g hg r i j flip axis z t).comp continuous_fst)
      ((generalStreetInnerWord_continuous_dot g hg r i j flip N).comp continuous_snd)
  let T : Set (ℝ×(Fin N→GeneralStreetBlockParamDot)) := Icc (0:ℝ) 1 ×ˢ K
  have hRep (x : ℝ×(Fin N→GeneralStreetBlockParamDot)) (hx : x∈T) :
      Function.uncurry Q x=paperCentralAugmentedRepresentationDot ρ (A x) := by
    have hδ := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap true).1
    have hη := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap false).1
    change Q' x.1 (C x.2)=paperCentralAugmentedRepresentationDot ρ
      (generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t x.1)
        (generalStreetInnerWordDot g r i j flip N x.2))
    rw [hVal x.1 hx.1 (C x.2) ⟨x.2,hx.2,rfl⟩,paperStreetAugmented_groupMul_dot]
    change h x.1*paperActualMatrixWordDot L Z (paperStreetDilatedScalarCoordinatesDot N τ x.2)=_
    rw [paperStreetDilatedScalarCoordinates_apply_dot,
      paperStreetActualNormalizedInnerWord_eq_dot ρ X Y swap r δc ηc τ i j flip x.2 hτ hδ hη]
  obtain ⟨decode,hDec,hLeft⟩ := paperActualCentralAugmented_parameter_decoder_dot ρ hρ hInjective T
    (isCompact_Icc.prod hK) A hA.continuousOn (Function.uncurry Q) hRep
  have h0 : (0:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have h1 : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hSub : Q 0 '' K ∪ Q 1 '' K⊆Function.uncurry Q '' T := by
    intro y hy
    rcases hy with hy|hy
    · obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨(0,x),⟨h0,hx⟩,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := hy
      exact ⟨(1,x),⟨h1,hx⟩,rfl⟩
  refine ⟨Q,V,u,decode,hContQ,hDec.mono hSub,
    fun p hp=>hLeft (0,p) ⟨h0,hp⟩,fun p hp=>hLeft (1,p) ⟨h1,hp⟩,?_,?_,?_⟩
  · intro s hs p hp
    exact hTimeDer s hs (C p) ⟨p,hp,rfl⟩
  · intro s hs p hp k
    have hc : ContDiff ℝ 1 (Q' s) := hQ'.comp (contDiff_const.prodMk contDiff_id)
    have hd := (hc.differentiable (by norm_num) (C p)).hasFDerivAt.comp p C.hasFDerivAt
    change fderiv ℝ (Q' s ∘ C) p (canonicalReserveDirectionDot N k)=_
    erw [hd.fderiv,ContinuousLinearMap.comp_apply,
      hParamDer s hs (C p) ⟨p,hp,rfl⟩,
      paperStreetActualPhysicalWordMatrix_column_dot,
      paperStreetDilatedScalarCoordinates_canonical_dot]
  · intro s hs
    exact (hSpeed s hs).2.2.2

#print axioms paperStreetActualGroupMul_continuous_dot
#print axioms paperStreetActualReserveMotion_continuous_dot
#print axioms paperStreetActualMatrix_realize_dot
end Flandrin.Graph
