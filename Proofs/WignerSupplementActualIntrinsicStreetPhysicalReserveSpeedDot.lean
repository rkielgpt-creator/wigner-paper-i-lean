module
public import WignerSupplementActualIntrinsicSymmetricReserveSpeedDot
public import WignerSupplementActualEnlargedFrameReserveRadiusThreeDot

@[expose] public section

/-! Literal intrinsic two-axis reserve speed in either physical
coordinate order. The same enlarged coarse frame is retained.
The three frozen real outer atoms cost M^9 and the moving
signed symmetric atom costs at most 6τ M^4 times the actual
fine/coarse ratio. These are true chart increment derivatives
in the actual two-center group, not a matrix representation. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Flandrin.Graph
open Set Filter Metric
open scoped Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

-- The actual selected half-curves are the same as the actual
-- physical reserve Word columns and sampled rank receiver.
def intrinsicStreetEnlargedHalfCurveDot (X Y : ℝ→G) (swap : Bool) (δc ηc τ : ℝ) :
    Bool→ℝ→IntrinsicStreetAugmentedGroupDot G :=
  intrinsicSelectedHalfCurveDot (intrinsicStreetAugmentedFirstCurveDot X swap)
    (intrinsicStreetAugmentedHalfCurveDot Y swap) (δc/τ) (ηc/τ)

theorem intrinsicStreetNormalizedSignedAtom_point_eq_dot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (X Y : ℝ→G) (swap : Bool) (r : ℝ) (i : MaskIndex) (inverse : Bool) (p : ℝ×ℝ)
    (τ δc ηc : ℝ) (hτ : 0<τ) (hδc : 0<δc) (hηc : 0<ηc) :
    let Z := intrinsicStreetEnlargedHalfCurveDot X Y swap δc ηc τ
    let cx := τ*(paperStreetCurvePhysicalScaleDot r i swap true/δc)*(if swap then p.2 else p.1)
    let cy := τ*(paperStreetCurvePhysicalScaleDot r i swap false/ηc)*(if swap then p.1 else p.2)
    intrinsicStreetAugmentDot
      (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swap) r inverse i p)=
      intrinsicSignedSymmetricAffineAtomDot (Z true) (Z false) (!inverse) cx 0 cy 0 0 := by
  let U := intrinsicStreetAugmentedFirstCurveDot X swap
  let V := intrinsicStreetAugmentedHalfCurveDot Y swap
  let Z := intrinsicStreetEnlargedHalfCurveDot X Y swap δc ηc τ
  let δf := paperStreetCurvePhysicalScaleDot r i swap true
  let ηf := paperStreetCurvePhysicalScaleDot r i swap false
  let x := if swap then p.2 else p.1
  let y := if swap then p.1 else p.2
  let cx := τ*(δf/δc)*x
  let cy := τ*(ηf/ηc)*y
  have hXarg : (if swap then (maskArgs r i p).2 else (maskArgs r i p).1)=δf*x := by
    cases swap <;> rfl
  have hYarg : (if swap then (maskArgs r i p).1 else (maskArgs r i p).2)=ηf*y := by
    cases swap <;> rfl
  have hX : Z true cx=U (δf*x) := congrArg U (paperEnlargedFrame_fine_argument_dot τ δc δf x hτ hδc)
  have hY : Z false cy=V (ηf*y) := congrArg V (paperEnlargedFrame_fine_argument_dot τ ηc ηf y hτ hηc)
  dsimp only
  change intrinsicStreetAugmentDot
      (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swap) r inverse i p)=
      intrinsicSignedSymmetricAffineAtomDot (Z true) (Z false) (!inverse) cx 0 cy 0 0
  rw [intrinsicStreetAugmented_signedAtom_dot,hXarg,hYarg]
  cases inverse <;> simp [intrinsicContractedSignedCurveDot,intrinsicSignedSymmetricAffineAtomDot,
    hX,hY,U,V,mul_inv_rev,mul_assoc]

/-- Frozen actual physical atom in the same enlarged frame.
The two actual physical axes lie in the original radius-three
cube; both contractions are positive and at most one. -/
theorem intrinsicStreetActualFrozenAtom_pointBound_dot {m : ℕ}
    (X Y : ℝ→G) (swap : Bool) (r : ℝ) (i : MaskIndex) (inverse : Bool)
    (p : ℝ×ℝ) (P : Submodule ℝ (E×(ℝ×ℝ))) (B : Module.Basis (Fin m) ℝ P)
    (q : (E×(ℝ×ℝ))→ₗ[ℝ]P) (hq : ∀ a : P,q (a:E×(ℝ×ℝ))=a)
    (δc ηc τ R M : ℝ) (hτ : 0<τ) (hδc : 0<δc) (hηc : 0<ηc)
    (hδf : 0<paperStreetCurvePhysicalScaleDot r i swap true ∧
      paperStreetCurvePhysicalScaleDot r i swap true≤δc)
    (hηf : 0<paperStreetCurvePhysicalScaleDot r i swap false ∧
      paperStreetCurvePhysicalScaleDot r i swap false≤ηc)
    (hR : 3*τ<R) (hM : 1≤M) (hp : |p.1|≤3 ∧ |p.2|≤3)
    (hData : IntrinsicBasisHalfFieldBoundDot (intrinsicTwoCenterProductChartDot C) P B q
      (intrinsicStreetEnlargedHalfCurveDot X Y swap δc ηc τ) R M) :
    let A := intrinsicStreetAugmentDot
      (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swap) r inverse i p)
    IntrinsicBasisGroupPointDot (intrinsicTwoCenterProductChartDot C) P B q A (M^3) := by
  let C' := intrinsicTwoCenterProductChartDot C
  let Z := intrinsicStreetEnlargedHalfCurveDot X Y swap δc ηc τ
  let δf := paperStreetCurvePhysicalScaleDot r i swap true
  let ηf := paperStreetCurvePhysicalScaleDot r i swap false
  let x := if swap then p.2 else p.1
  let y := if swap then p.1 else p.2
  let cx := τ*(δf/δc)*x
  let cy := τ*(ηf/ηc)*y
  have hx : |x|≤3 := by cases swap <;> simp [x,hp.1,hp.2]
  have hy : |y|≤3 := by cases swap <;> simp [y,hp.1,hp.2]
  have hδ : 0≤δf/δc ∧ δf/δc≤1 := ⟨(div_pos hδf.1 hδc).le,(div_le_one hδc).mpr hδf.2⟩
  have hη : 0≤ηf/ηc ∧ ηf/ηc≤1 := ⟨(div_pos hηf.1 hηc).le,(div_le_one hηc).mpr hηf.2⟩
  have hcx : cx∈Ioo (-R) R := by
    simpa only [cx,mul_one] using
      paperEnlargedFrame_fine_path_argument_three_dot τ R (δf/δc) x 1 hτ hR hδ hx (by simp)
  have hcy : cy∈Ioo (-R) R := by
    simpa only [cy,mul_one] using
      paperEnlargedFrame_fine_path_argument_three_dot τ R (ηf/ηc) y 1 hτ hR hη hy (by simp)
  have ha := intrinsicBasisSignedSymmetricAffineAtom_speed_dot C' P B q hq Z R M hM hData
    (!inverse) cx 0 cy 0 0
    (by simpa only [zero_mul,add_zero] using hcx)
    (by simpa only [zero_mul,add_zero] using hcy)
  dsimp only
  rw [intrinsicStreetNormalizedSignedAtom_point_eq_dot X Y swap r i inverse p τ δc ηc hτ hδc hηc]
  exact ha.point

/-- The true chronological three frozen outer atoms have
actual normalized point cap M^9. The required inverse-adjoint
of their ordered product is part of that same point data. -/
theorem intrinsicStreetActualFrozenSuffix_pointBound_dot {m : ℕ}
    (X Y : ℝ→G) (swap : Bool) (r : ℝ) (hr : 0<r)
    (i j : MaskIndex) (flip : Bool) (p : Fin 3→ℝ×ℝ)
    (P : Submodule ℝ (E×(ℝ×ℝ))) (B : Module.Basis (Fin m) ℝ P)
    (q : (E×(ℝ×ℝ))→ₗ[ℝ]P) (hq : ∀ a : P,q (a:E×(ℝ×ℝ))=a)
    (τ R M : ℝ) (hτ : 0<τ) (hR : 3*τ<R) (hM : 1≤M)
    (hp : ∀ k,|(p k).1|≤3 ∧ |(p k).2|≤3)
    (hData : IntrinsicBasisHalfFieldBoundDot (intrinsicTwoCenterProductChartDot C) P B q
      (intrinsicStreetEnlargedHalfCurveDot X Y swap
        (paperStreetCurveCoarseScaleDot r i j swap true)
        (paperStreetCurveCoarseScaleDot r i j swap false) τ) R M) :
    let D := intrinsicStreetAugmentDot
      (generalStreetReserveSuffixDot (paperStreetActualProductCurveDot X Y swap) r i j flip p)
    IntrinsicBasisGroupPointDot (intrinsicTwoCenterProductChartDot C) P B q D (M^9) := by
  let C' := intrinsicTwoCenterProductChartDot C
  let g := paperStreetActualProductCurveDot X Y swap
  let δc := paperStreetCurveCoarseScaleDot r i j swap true
  let ηc := paperStreetCurveCoarseScaleDot r i j swap false
  have hδc := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap true).1
  have hηc := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap false).1
  let a := fun k : Fin 3=>intrinsicStreetAugmentDot
    (generalStreetBlockGroupFamilyDot g r i j flip k.succ (p k))
  have hAtom (k : Fin 3) : IntrinsicBasisGroupPointDot C' P B q (a k) (M^3) := by
    let l := paperStreetBlockMaskDot i j k.succ
    have hl : l=i ∨ l=j := by fin_cases k <;> simp [l,paperStreetBlockMaskDot]
    have hScale (first : Bool) : 0<paperStreetCurvePhysicalScaleDot r l swap first ∧
        paperStreetCurvePhysicalScaleDot r l swap first≤paperStreetCurveCoarseScaleDot r i j swap first := by
      refine ⟨(paperStreetCurvePhysicalScale_pos_le_dot hr l swap first).1,?_⟩
      rcases hl with hl|hl
      · rw [hl]; exact le_max_left _ _
      · rw [hl]; exact le_max_right _ _
    have ha := intrinsicStreetActualFrozenAtom_pointBound_dot C X Y swap r l
      (!(paperStreetBlockForwardDot flip k.succ)) (p k) P B q hq δc ηc τ R M
      hτ hδc hηc (hScale true) (hScale false) hR hM (hp k) hData
    simpa only [a,g,l,paperStreetBlockGroupFamily_literal_dot] using ha
  have hMn : 0≤M^3 := pow_nonneg (zero_le_one.trans hM) _
  have hProd := intrinsicBasisGroupPoint_mul_dot C' P B q hq (mul_nonneg hMn hMn) hMn
    (intrinsicBasisGroupPoint_mul_dot C' P B q hq hMn hMn (hAtom 0) (hAtom 1)) (hAtom 2)
  let D := intrinsicStreetAugmentDot (generalStreetReserveSuffixDot g r i j flip p)
  have he : D=a 0*a 1*a 2 := by
    simp [D,generalStreetReserveSuffixDot,intrinsicStreetAugmented_orderedGroup_dot,
      a,List.ofFn_succ,mul_assoc]
  dsimp only
  change IntrinsicBasisGroupPointDot C' P B q D (M^9)
  rw [he]
  simpa only [show (M^3*M^3)*M^3=M^9 by ring] using hProd

/-- Actual moving reserved atom as its actual signed symmetric
path in the same normalized frame. Only the selected physical
fine axis moves; the inactive axis is the genuine frozen
parameter. The exact fine/coarse ratio is retained. -/
theorem intrinsicStreetActualMovingAtom_speed_dot {m : ℕ}
    (X Y : ℝ→G) (swap axis : Bool) (r : ℝ) (hr : 0<r) (i j : MaskIndex)
    (flip : Bool) (other t s : ℝ) (hz : |other|≤3) (ht : |t|≤3) (hs : |s|≤1)
    (P : Submodule ℝ (E×(ℝ×ℝ))) (B : Module.Basis (Fin m) ℝ P)
    (q : (E×(ℝ×ℝ))→ₗ[ℝ]P) (hq : ∀ a : P,q (a:E×(ℝ×ℝ))=a)
    (τ R M : ℝ) (hτ : 0<τ) (hR : 3*τ<R) (hM : 1≤M)
    (hData : IntrinsicBasisHalfFieldBoundDot (intrinsicTwoCenterProductChartDot C) P B q
      (intrinsicStreetEnlargedHalfCurveDot X Y swap
        (paperStreetCurveCoarseScaleDot r i j swap true)
        (paperStreetCurveCoarseScaleDot r i j swap false) τ) R M) :
    let A := fun u=>intrinsicStreetAugmentDot
      (generalStreetReserveAtomDot (paperStreetActualProductCurveDot X Y swap) r i flip axis other (u*t))
    IntrinsicBasisPathPointDot (intrinsicTwoCenterProductChartDot C) P B q A s (M^3)
      (6*τ*M^4*|generalStreetAxisScaleDot axis r i /
        max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)|) := by
  let C' := intrinsicTwoCenterProductChartDot C
  let δc := paperStreetCurveCoarseScaleDot r i j swap true
  let ηc := paperStreetCurveCoarseScaleDot r i j swap false
  let δf := paperStreetCurvePhysicalScaleDot r i swap true
  let ηf := paperStreetCurvePhysicalScaleDot r i swap false
  let Z := intrinsicStreetEnlargedHalfCurveDot X Y swap δc ηc τ
  let a := if swap then !axis else axis
  let cx := if a then τ*(δf/δc)*other else 0
  let dx := if a then 0 else τ*(δf/δc)*t
  let cy := if a then 0 else τ*(ηf/ηc)*other
  let dy := if a then τ*(ηf/ηc)*t else 0
  have hδc := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap true).1
  have hηc := (paperStreetCurveCoarseScale_pos_le_dot hr i j swap false).1
  have hδf : 0<δf ∧ δf≤δc :=
    ⟨(paperStreetCurvePhysicalScale_pos_le_dot hr i swap true).1,le_max_left _ _⟩
  have hηf : 0<ηf ∧ ηf≤ηc :=
    ⟨(paperStreetCurvePhysicalScale_pos_le_dot hr i swap false).1,le_max_left _ _⟩
  have hδ : 0≤δf/δc ∧ δf/δc≤1 := ⟨(div_pos hδf.1 hδc).le,(div_le_one hδc).mpr hδf.2⟩
  have hη : 0≤ηf/ηc ∧ ηf/ηc≤1 := ⟨(div_pos hηf.1 hηc).le,(div_le_one hηc).mpr hηf.2⟩
  have hx : cx+dx*s∈Ioo (-R) R := by
    cases ha : a
    · simpa [cx,dx,ha] using paperEnlargedFrame_fine_path_argument_three_dot τ R
        (δf/δc) t s hτ hR hδ ht hs
    · simpa [cx,dx,ha] using paperEnlargedFrame_fine_path_argument_three_dot τ R
        (δf/δc) other 1 hτ hR hδ hz (by simp)
  have hy : cy+dy*s∈Ioo (-R) R := by
    cases ha : a
    · simpa [cy,dy,ha] using paperEnlargedFrame_fine_path_argument_three_dot τ R
        (ηf/ηc) other 1 hτ hR hη hz (by simp)
    · simpa [cy,dy,ha] using paperEnlargedFrame_fine_path_argument_three_dot τ R
        (ηf/ηc) t s hτ hR hη ht hs
  let A := fun u=>intrinsicStreetAugmentDot
    (generalStreetReserveAtomDot (paperStreetActualProductCurveDot X Y swap) r i flip axis other (u*t))
  have he : A=intrinsicSignedSymmetricAffineAtomDot (Z true) (Z false) flip cx dx cy dy := by
    funext u
    let p := reserveFinePairDot axis other (u*t)
    change intrinsicStreetAugmentDot
      (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swap) r (!flip) i p)=_
    rw [intrinsicStreetNormalizedSignedAtom_point_eq_dot X Y swap r i (!flip) p τ δc ηc hτ hδc hηc]
    have hX : τ*(δf/δc)*(if swap then p.2 else p.1)=cx+dx*u := by
      cases swap <;> cases axis <;> simp [p,reserveFinePairDot,cx,dx,a] <;> ring
    have hY : τ*(ηf/ηc)*(if swap then p.1 else p.2)=cy+dy*u := by
      cases swap <;> cases axis <;> simp [p,reserveFinePairDot,cy,dy,a] <;> ring
    simp only [intrinsicSignedSymmetricAffineAtomDot,zero_mul,add_zero,Bool.not_not]
    rw [hX,hY]
  have hA := intrinsicBasisSignedSymmetricAffineAtom_speed_dot C' P B q hq Z R M hM hData
    flip cx dx cy dy s hx hy
  rw [←he] at hA
  have hRatio : (if a then ηf/ηc else δf/δc)=generalStreetAxisScaleDot axis r i /
      max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j) :=
    paperStreetCurveFineAxis_ratio_dot r i j swap axis
  have hRatioN : 0≤(if a then ηf/ηc else δf/δc) := by
    cases a <;> simp [hδ.1,hη.1]
  have hSlope : |dx|+2*|dy|≤6*τ*(if a then ηf/ηc else δf/δc) := by
    cases ha : a
    · have hdx : dx=τ*(δf/δc)*t := by simp [dx,ha]
      have hdy : dy=0 := by simp [dy,ha]
      have hClock : (if false then ηf/ηc else δf/δc)=δf/δc := rfl
      rw [hdx,hdy,hClock,abs_zero,mul_zero,add_zero,abs_mul,abs_mul,abs_of_pos hτ,abs_of_nonneg hδ.1]
      calc
        τ*(δf/δc)*|t|≤τ*(δf/δc)*3 :=
          mul_le_mul_of_nonneg_left ht (mul_nonneg hτ.le hδ.1)
        _≤6*τ*(δf/δc) := by nlinarith [mul_nonneg hτ.le hδ.1]
    · have hdx : dx=0 := by simp [dx,ha]
      have hdy : dy=τ*(ηf/ηc)*t := by simp [dy,ha]
      have hClock : (if true then ηf/ηc else δf/δc)=ηf/ηc := rfl
      rw [hdx,hdy,hClock,abs_zero,zero_add,abs_mul,abs_mul,abs_of_pos hτ,abs_of_nonneg hη.1]
      calc
        2*(τ*(ηf/ηc)*|t|)≤2*(τ*(ηf/ηc)*3) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht (mul_nonneg hτ.le hη.1)) (by norm_num)
        _=6*τ*(ηf/ηc) := by ring
  dsimp only
  apply intrinsicBasisPathPoint_speed_mono_dot C' P B q hA
  calc
    M^4*(|dx|+2*|dy|)≤M^4*(6*τ*(if a then ηf/ηc else δf/δc)) :=
      mul_le_mul_of_nonneg_left hSlope (pow_nonneg (zero_le_one.trans hM) _)
    _=6*τ*M^4*|(if a then ηf/ηc else δf/δc)| := by rw [abs_of_nonneg hRatioN]; ring
    _=_ := by rw [hRatio]

/-- Actual reserve path on its original physical outer cube.
The true normalized left velocity for both coordinate orders
is at most 6τ M^13 times the literal one-axis ratio.
The theorem proves an actual increment derivative at every
s∈[0,1] and h(0)=1, not an ambient matrix proxy. -/
theorem intrinsicStreetActualReserveMotion_leftSpeed_dot {m : ℕ}
    (X Y : ℝ→G) (swap axis : Bool) (r : ℝ) (hr : 0<r) (i j : MaskIndex)
    (flip : Bool) (z : ReservedOtherParamDot) (t : ℝ)
    (hz : z∈closedBall (0:ReservedOtherParamDot) 3) (ht : t∈closedBall (0:ℝ) 3)
    (P : Submodule ℝ (E×(ℝ×ℝ))) (B : Module.Basis (Fin m) ℝ P)
    (q : (E×(ℝ×ℝ))→ₗ[ℝ]P) (hq : ∀ a : P,q (a:E×(ℝ×ℝ))=a)
    (τ R M : ℝ) (hτ : 0<τ) (hR : 3*τ<R) (hM : 1≤M)
    (hData : IntrinsicBasisHalfFieldBoundDot (intrinsicTwoCenterProductChartDot C) P B q
      (intrinsicStreetEnlargedHalfCurveDot X Y swap
        (paperStreetCurveCoarseScaleDot r i j swap true)
        (paperStreetCurveCoarseScaleDot r i j swap false) τ) R M) :
    let C' := intrinsicTwoCenterProductChartDot C
    let h := fun s=>intrinsicStreetAugmentDot
      (generalStreetActualReserveMotionDot (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t s)
    h 0=1 ∧ ∀ s∈Icc (0:ℝ) 1,ContinuousAt h s ∧ ∃ w : Fin m→ℝ,
      HasDerivAt (fun u : ℝ=>C'.chart ((h s)⁻¹*h (s+u)))
        (intrinsicBasisAmbientEmbeddingDot P B w) 0 ∧
      ‖w‖≤6*τ*M^13*|generalStreetAxisScaleDot axis r i /
        max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)| := by
  let C' := intrinsicTwoCenterProductChartDot C
  let g := paperStreetActualProductCurveDot X Y swap
  let A := fun u=>intrinsicStreetAugmentDot (generalStreetReserveAtomDot g r i flip axis z.2 (u*t))
  let D := intrinsicStreetAugmentDot (generalStreetReserveSuffixDot g r i j flip z.1)
  let h := fun s=>intrinsicStreetAugmentDot (generalStreetActualReserveMotionDot g r i j flip axis z t s)
  have he : h=(fun s=>D⁻¹*(A 0)⁻¹*A s*D) := by
    funext s
    simp [h,A,D,generalStreetActualReserveMotionDot,generalStreetReserveMotionDot,
      intrinsicStreetAugment_mul_dot,intrinsicStreetAugment_inv_dot,mul_assoc]
  have hzN : ‖z‖≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have hz₂ : |z.2|≤3 := by rw [←Real.norm_eq_abs]; exact (norm_snd_le z).trans hzN
  have hz₁ (k : Fin 3) : |(z.1 k).1|≤3 ∧ |(z.1 k).2|≤3 := by
    have hn : ‖z.1 k‖≤3 :=
      (norm_le_pi_norm z.1 k).trans ((norm_fst_le z).trans hzN)
    constructor
    · rw [←Real.norm_eq_abs]; exact (norm_fst_le (z.1 k)).trans hn
    · rw [←Real.norm_eq_abs]; exact (norm_snd_le (z.1 k)).trans hn
  have ht₀ : |t|≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht
  have hD := intrinsicStreetActualFrozenSuffix_pointBound_dot C X Y swap r hr i j flip z.1 P B q hq
    τ R M hτ hR hM hz₁ hData
  dsimp only
  change h 0=1 ∧ ∀ s∈Icc (0:ℝ) 1,ContinuousAt h s ∧ ∃ w : Fin m→ℝ,
    HasDerivAt (fun u : ℝ=>C'.chart ((h s)⁻¹*h (s+u))) (intrinsicBasisAmbientEmbeddingDot P B w) 0 ∧
    ‖w‖≤6*τ*M^13*|generalStreetAxisScaleDot axis r i /
      max (generalStreetAxisScaleDot axis r i) (generalStreetAxisScaleDot axis r j)|
  refine ⟨by rw [he]; group,?_⟩
  intro s hs
  have hs₀ : |s|≤1 := abs_le.mpr ⟨by linarith [hs.1],hs.2⟩
  have hA := intrinsicStreetActualMovingAtom_speed_dot C X Y swap axis r hr i j flip z.2 t s
    hz₂ ht₀ hs₀ P B q hq τ R M hτ hR hM hData
  have hMotion := intrinsicBasisReserveShift_leftIncrement_dot C' P B q hq A D s (M^3) (M^9) _
    (pow_nonneg (zero_le_one.trans hM) _) hA hD
  rw [he]
  obtain ⟨w,hw,hV⟩ := hMotion.2.2
  refine ⟨hMotion.2.1,⟨w,hw,?_⟩⟩
  calc
    _≤_ := hV
    _=_ := by ring

#print axioms intrinsicStreetNormalizedSignedAtom_point_eq_dot
#print axioms intrinsicStreetActualFrozenAtom_pointBound_dot
#print axioms intrinsicStreetActualFrozenSuffix_pointBound_dot
#print axioms intrinsicStreetActualMovingAtom_speed_dot
#print axioms intrinsicStreetActualReserveMotion_leftSpeed_dot
end Wigner.Supplement51.Parametric
