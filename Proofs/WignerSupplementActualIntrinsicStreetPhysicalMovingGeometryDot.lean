module
public import WignerSupplementActualIntrinsicStreetMovingCollarDot

@[expose] public section

/-! Actual physical shared-V realization in the same frame.
The literal reserve motion, literal repeated inner word,
all canonical scalar directions, true normalized left speed
and true normalized right columns are retained. The actual
two-center chart has an unaugmenting continuous decoder on
the compact endpoint image. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Flandrin.Graph
open Set Filter Metric Matrix
open scoped Topology ContDiff Matrix

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

def intrinsicStreetUnaugmentDot (z : IntrinsicStreetAugmentedGroupDot G) : GeneralStreetSpaceDot G :=
  (z.1,Multiplicative.toAdd z.2)

omit [Group G] [IsTopologicalGroup G] in
theorem intrinsicStreetUnaugment_continuous_dot :
    Continuous (intrinsicStreetUnaugmentDot : IntrinsicStreetAugmentedGroupDot G→GeneralStreetSpaceDot G) :=
  continuous_fst.prodMk (((Homeomorph.ofAdd : (ℝ×ℝ) ≃ₜ Multiplicative (ℝ×ℝ)).symm.continuous).comp continuous_snd)

omit [Group G] [IsTopologicalGroup G] in
theorem intrinsicStreetAugment_continuous_dot :
    Continuous (intrinsicStreetAugmentDot : GeneralStreetSpaceDot G→IntrinsicStreetAugmentedGroupDot G) :=
  continuous_fst.prodMk (((Homeomorph.ofAdd : (ℝ×ℝ) ≃ₜ Multiplicative (ℝ×ℝ)).continuous).comp continuous_snd)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] in
theorem intrinsicStreetUnaugment_augment_dot (z : GeneralStreetSpaceDot G) :
    intrinsicStreetUnaugmentDot (intrinsicStreetAugmentDot z)=z := rfl

theorem intrinsicStreetActualProductCurve_continuous_dot (X Y : ℝ→G)
    (hX : Continuous X) (hY : Continuous Y) (swap : Bool) :
    Continuous (paperStreetActualProductCurveDot X Y swap) := by
  cases swap
  · exact ((hY.comp continuous_snd).mul (hX.comp continuous_fst)).mul (hY.comp continuous_snd)
  · exact ((hY.comp continuous_fst).mul (hX.comp continuous_snd)).mul (hY.comp continuous_fst)

/-- Both actual physical orders. The analytic endpoint collar
is the true one proved for the fixed original word count,
and point-data bounds come from the same max frame as the
actual normalized physical column matrix. -/
theorem intrinsicStreetActualPhysicalMovingGeometry_dot {m n : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y)
    (swap axis : Bool) (r : ℝ) (hr : 0<r) (i j : MaskIndex) (flip : Bool)
    (z : ReservedOtherParamDot) (t : ℝ) (hz : z∈closedBall (0:ReservedOtherParamDot) 3)
    (ht : t∈closedBall (0:ℝ) 3)
    (P : Submodule ℝ (E×(ℝ×ℝ))) (B : Module.Basis (Fin m) ℝ P)
    (q : (E×(ℝ×ℝ))→ₗ[ℝ]P) (hq : ∀ a : P,q (a:E×(ℝ×ℝ))=a)
    (τ R M : ℝ) (hτ : 0<τ) (hR : 4*τ<R) (hM : 1≤M)
    (hData : IntrinsicBasisHalfFieldBoundDot (intrinsicTwoCenterProductChartDot C) P B q
      (intrinsicStreetEnlargedHalfCurveDot X Y swap
        (paperStreetCurveCoarseScaleDot r i j swap true)
        (paperStreetCurveCoarseScaleDot r i j swap false) τ) R M)
    (hCollar : ∀ x∈intrinsicMovingOpenDomainDot (Fin n→GeneralStreetBlockParamDot),
      OneParamActualEndpointPairAtDot (intrinsicTwoCenterProductChartDot C)
        (fun y : ℝ×(Fin n→GeneralStreetBlockParamDot)=>intrinsicStreetAugmentDot
          (generalStreetActualReserveMotionDot (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t y.1))
        (fun y=>intrinsicRankPhysicalWordDot X Y swap r i j flip y.2) x) :
    let C' := intrinsicTwoCenterProductChartDot C
    let g := paperStreetActualProductCurveDot X Y swap
    let Z := intrinsicStreetEnlargedHalfCurveDot X Y swap
      (paperStreetCurveCoarseScaleDot r i j swap true) (paperStreetCurveCoarseScaleDot r i j swap false) τ
    let Zk := fun k : ReserveScalarIndexDot n=>Z (paperStreetScalarIsXDot swap k.2.2)
    let bk := fun k : ReserveScalarIndexDot n=>paperStreetBlockForwardDot flip k.2.1
    let ak := fun k : ReserveScalarIndexDot n=>paperStreetNormalizedLetterRatioDot r i j swap k
    let Wmat := fun x=>paperStreetFiniteSlotMatrixDot
      (intrinsicStreetActualPhysicalWordMatrixDot C' P B q Zk bk ak swap τ x)
    ∃ (Q : ℝ→(Fin n→GeneralStreetBlockParamDot)→E×(ℝ×ℝ))
      (V : ℝ→(Fin n→GeneralStreetBlockParamDot)→(Fin m→ℝ)→L[ℝ](E×(ℝ×ℝ)))
      (u : ℝ→Fin m→ℝ) (decode : E×(ℝ×ℝ)→GeneralStreetSpaceDot G),
      ContDiff ℝ 1 (Function.uncurry Q) ∧
      ContinuousOn decode (generalStreetEndpointImageDot Q) ∧
      (∀ x∈generalStreetInnerCubeDot n,decode (Q 0 x)=generalStreetGroupMulDot
        (generalStreetActualReserveMotionDot g r i j flip axis z t 0)
        (generalStreetInnerWordDot g r i j flip n x)) ∧
      (∀ x∈generalStreetInnerCubeDot n,decode (Q 1 x)=generalStreetGroupMulDot
        (generalStreetActualReserveMotionDot g r i j flip axis z t 1)
        (generalStreetInnerWordDot g r i j flip n x)) ∧
      (∀ s∈Icc (0:ℝ) 1,∀ x∈generalStreetInnerCubeDot n,
        HasDerivAt (fun y=>Q y x) (V s x (u s)) s) ∧
      (∀ s∈Icc (0:ℝ) 1,∀ x∈generalStreetInnerCubeDot n,∀ k : Fin (paperStreetSlotCountDot n),
        fderiv ℝ (Q s) x (paperStreetFiniteDirectionDot n k)=V s x (Wmat x *ᵥ Pi.single k 1)) ∧
      (∀ s∈Icc (0:ℝ) 1,‖u s‖≤6*τ*M^13*
        |generalStreetAxisScaleDot axis r i /
          max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)|) := by
  let C' := intrinsicTwoCenterProductChartDot C
  let g := paperStreetActualProductCurveDot X Y swap
  let Z := intrinsicStreetEnlargedHalfCurveDot X Y swap
    (paperStreetCurveCoarseScaleDot r i j swap true) (paperStreetCurveCoarseScaleDot r i j swap false) τ
  let Zk := fun k : ReserveScalarIndexDot n=>Z (paperStreetScalarIsXDot swap k.2.2)
  let bk := fun k : ReserveScalarIndexDot n=>paperStreetBlockForwardDot flip k.2.1
  let ak := fun k : ReserveScalarIndexDot n=>paperStreetNormalizedLetterRatioDot r i j swap k
  let h := fun s=>intrinsicStreetAugmentDot (generalStreetActualReserveMotionDot g r i j flip axis z t s)
  let W := intrinsicRankPhysicalWordDot (n:=n) X Y swap r i j flip
  let Wmat := fun x=>paperStreetFiniteSlotMatrixDot
    (intrinsicStreetActualPhysicalWordMatrixDot C' P B q Zk bk ak swap τ x)
  let S := intrinsicBasisAmbientEmbeddingDot P B
  let Xp := Fin n→GeneralStreetBlockParamDot
  let A := fun v=>intrinsicStreetAugmentDot (generalStreetReserveAtomDot g r i flip axis z.2 (v*t))
  let D := intrinsicStreetAugmentDot (generalStreetReserveSuffixDot g r i j flip z.1)
  have hg : Continuous g := intrinsicStreetActualProductCurve_continuous_dot X Y hX.continuous hY.continuous swap
  have hA : Continuous A :=
    intrinsicStreetAugment_continuous_dot.comp ((generalStreetReserveAtom_continuous_dot g hg r i flip axis).comp
      (continuous_const.prodMk (continuous_id.mul continuous_const)))
  have hh : Continuous h := by
    have he : h=(fun u=>D⁻¹*(A 0)⁻¹*A u*D) := by
      funext u
      simp [h,A,D,generalStreetActualReserveMotionDot,generalStreetReserveMotionDot,
        intrinsicStreetAugment_mul_dot,intrinsicStreetAugment_inv_dot,mul_assoc]
    rw [he]
    exact (continuous_const.mul hA).mul continuous_const
  have hW : Continuous W := intrinsicStreetAugment_continuous_dot.comp
    (generalStreetInnerWord_continuous_dot g hg r i j flip n)
  have hs := intrinsicStreetActualReserveMotion_leftSpeed_dot C X Y swap axis r hr i j flip z t hz ht
    P B q hq τ R M hτ (by linarith) hM hData
  classical
  let u : ℝ→Fin m→ℝ := fun s=>if hs' : s∈Icc (0:ℝ) 1 then
    Classical.choose (hs.2 s hs').2 else 0
  have hLeft (s : ℝ) (hs' : s∈Icc (0:ℝ) 1) :
      HasDerivAt (fun v : ℝ=>C'.chart ((h s)⁻¹*h (s+v))) (S (u s)) 0 := by
    simpa only [u,dite_eq_left hs'] using (Classical.choose_spec (hs.2 s hs').2).1
  have hSpeed (s : ℝ) (hs' : s∈Icc (0:ℝ) 1) : ‖u s‖≤6*τ*M^13*
      |generalStreetAxisScaleDot axis r i /
        max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)| := by
    simpa only [u,dite_eq_left hs'] using (Classical.choose_spec (hs.2 s hs').2).2
  have hWord (x : Xp) :
      intrinsicActualOrderedWordDot (fun k=>intrinsicContractedSignedCurveDot (Zk k) (bk k) (ak k))
        (paperStreetScalarInnerWordDot n swap) (paperStreetDilatedScalarCoordinatesDot n τ x)=W x :=
    intrinsicStreetActualNormalizedInnerWord_eq_dot X Y swap hr hτ i j flip x
  have hRight (x : Xp) (hx : x∈closedBall (0:Xp) 3) (k : Fin (paperStreetSlotCountDot n)) :
      HasDerivAt (fun v : ℝ=>C'.chart
        (W (x+v•paperStreetFiniteDirectionDot n k)*(W x)⁻¹)) (S (Wmat x *ᵥ Pi.single k 1)) 0 := by
    have hArg (i : ReserveScalarIndexDot n) :
        paperStreetDilatedScalarCoordinatesDot n τ x i∈Ioo (-R) R :=
      abs_lt.mp (paperStreetCoefficientArgument_ballFour_dot τ R hτ hR x
        (closedBall_subset_ball (by norm_num : (3:ℝ)<4) hx) i)
    have hLocal (i₀ : ReserveScalarIndexDot n) :
        IntrinsicActualLocalCurvePointDot C' P (Zk i₀)
          (ak i₀*(paperStreetDilatedScalarCoordinatesDot n τ x i₀)) := by
      have hRatio := paperStreetNormalizedLetterRatio_pos_le_dot hr i j swap i₀
      apply hData.localData (paperStreetScalarIsXDot swap i₀.2.2)
      apply abs_lt.mp
      rw [abs_mul,abs_of_pos hRatio.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) hRatio.2).trans_lt (abs_lt.mpr (hArg i₀))
    have hd := intrinsicStreetActualPhysicalWord_rightIncrement_dot C' P B q hq Zk bk ak swap τ
      x (paperStreetFiniteDirectionDot n k) (fun k=>hData.continuous (paperStreetScalarIsXDot swap k.2.2)) hLocal
    have he : (fun v : ℝ=>C'.chart
      (intrinsicActualOrderedWordDot (fun j=>intrinsicContractedSignedCurveDot (Zk j) (bk j) (ak j))
        (paperStreetScalarInnerWordDot n swap) (paperStreetDilatedScalarCoordinatesDot n τ (x+v•paperStreetFiniteDirectionDot n k))*
        (intrinsicActualOrderedWordDot (fun j=>intrinsicContractedSignedCurveDot (Zk j) (bk j) (ak j))
          (paperStreetScalarInnerWordDot n swap) (paperStreetDilatedScalarCoordinatesDot n τ x))⁻¹))=
      (fun v : ℝ=>C'.chart (W (x+v•paperStreetFiniteDirectionDot n k)*(W x)⁻¹)) := by
      funext v
      rw [hWord,hWord]
    dsimp only at hd
    rw [he] at hd
    have hCol : Wmat x *ᵥ Pi.single k 1=
        intrinsicStreetActualPhysicalWordColumnsDot C' P B q Zk bk ak swap τ x (paperStreetFiniteDirectionDot n k) := by
      change paperStreetFiniteSlotMatrixDot
        (intrinsicStreetActualPhysicalWordMatrixDot C' P B q Zk bk ak swap τ x) *ᵥ Pi.single k 1=_
      rw [paperStreetFiniteSlotMatrix_column_dot,Matrix.mulVec_single_one]
      rfl
    rw [hCol]
    exact hd
  obtain ⟨Q,hQ,_,hDec,hDecode,hDeriv⟩ := intrinsicActualMovingEndpoint_geometry_dot C' S h W u
    (paperStreetFiniteDirectionDot n) (fun x k=>Wmat x *ᵥ Pi.single k 1) hh hW hCollar hLeft hRight
  let V := fun s x=>(fderiv ℝ (oneParamActualInsertChartDot C' (h s) (W x)) 0).comp S
  let decode := intrinsicStreetUnaugmentDot ∘ C'.chart.symm
  have hImage : generalStreetEndpointImageDot Q⊆(Function.uncurry Q) '' intrinsicMovingCompactDomainDot Xp := by
    intro e he
    rcases he with he|he
    · obtain ⟨x,hx,rfl⟩ := he
      exact ⟨(0,x),⟨by simp,hx⟩,rfl⟩
    · obtain ⟨x,hx,rfl⟩ := he
      exact ⟨(1,x),⟨by simp,hx⟩,rfl⟩
  have hDec' : ContinuousOn decode (generalStreetEndpointImageDot Q) :=
    intrinsicStreetUnaugment_continuous_dot.comp_continuousOn (hDec.mono hImage)
  have hEq (s : ℝ) (hs' : s∈Icc (0:ℝ) 1) (x : Xp) (hx : x∈generalStreetInnerCubeDot n) :
      decode (Q s x)=generalStreetGroupMulDot (generalStreetActualReserveMotionDot g r i j flip axis z t s)
        (generalStreetInnerWordDot g r i j flip n x) := by
    rw [show decode (Q s x)=intrinsicStreetUnaugmentDot (C'.chart.symm (Q s x)) by rfl,
      hDecode (s,x) ⟨hs',hx⟩]
    change intrinsicStreetUnaugmentDot (intrinsicStreetAugmentDot
      (generalStreetActualReserveMotionDot g r i j flip axis z t s)*
      intrinsicStreetAugmentDot (generalStreetInnerWordDot g r i j flip n x))=_
    rw [←intrinsicStreetAugment_mul_dot,intrinsicStreetUnaugment_augment_dot]
  dsimp only
  exact ⟨Q,V,u,decode,hQ,hDec',hEq 0 (by simp),hEq 1 (by simp),
    fun s hs' x hx=>(hDeriv s hs' x hx).1,fun s hs' x hx k=>(hDeriv s hs' x hx).2 k,hSpeed⟩

#print axioms intrinsicStreetUnaugment_continuous_dot
#print axioms intrinsicStreetAugment_continuous_dot
#print axioms intrinsicStreetUnaugment_augment_dot
#print axioms intrinsicStreetActualProductCurve_continuous_dot
#print axioms intrinsicStreetActualPhysicalMovingGeometry_dot
end Wigner.Supplement51.Parametric
