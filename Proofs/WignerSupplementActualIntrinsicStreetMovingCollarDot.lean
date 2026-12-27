module
public import WignerSupplementActualIntrinsicSharedMovingEndpointDot
public import WignerSupplementActualIntrinsicTwoAxisPhysicalChartCollarDot

@[expose] public section

/-! Actual physical moving endpoint collar. The original
physical times of the two moving-atom copies, three frozen
suffix atoms and full finite inner word form one true finite
real parameter space. Each curve is an actual analytic
expression through the identity. The common local analytic
collar is chosen before any physical scales, frame, mesh or
reserve parameters, and simultaneously for both physical
coordinate orders and signs. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Flandrin.Graph
open Set Filter Metric
open scoped Topology ContDiff

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

theorem intrinsicChartExpr_pullback_zero_dot {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : X→G} (h : OneParamChartAnalyticExprDot C f 0) (L : Y→L[ℝ]X) :
    OneParamChartAnalyticExprDot C (f ∘ L) 0 := by
  have hc : ContinuousAt f (L 0) := by rw [map_zero]; exact h.continuous_at
  have ha : AnalyticAt ℝ (fun x=>C.chart (f x)) (L 0) := by rw [map_zero]; exact h.analytic
  exact ⟨by simpa only [Function.comp_apply,map_zero] using h.identity,
    hc.comp L.continuous.continuousAt,ha.comp (L.analyticAt 0)⟩

def intrinsicStreetOriginalSignedAtomDot (X Y : ℝ→G) (swap inverse : Bool)
    (p : ℝ×ℝ) : IntrinsicStreetAugmentedGroupDot G :=
  intrinsicSignedSymmetricAffineAtomDot (intrinsicStreetAugmentedFirstCurveDot X swap)
    (intrinsicStreetAugmentedHalfCurveDot Y swap) (!inverse)
    (if swap then p.2 else p.1) 0 (if swap then p.1 else p.2) 0 0

theorem intrinsicStreetOriginalSignedAtom_expr_dot (X Y : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y)
    (swap inverse : Bool) :
    OneParamChartAnalyticExprDot (intrinsicTwoCenterProductChartDot C)
      (intrinsicStreetOriginalSignedAtomDot X Y swap inverse) 0 := by
  let C' := intrinsicTwoCenterProductChartDot C
  let U := intrinsicStreetAugmentedFirstCurveDot X swap
  let V := intrinsicStreetAugmentedHalfCurveDot Y swap
  have hU := intrinsicStreetAugmentedFirstCurve_analytic_dot C X hX swap
  have hV := intrinsicStreetAugmentedHalfCurve_analytic_dot C Y hY swap
  let A : (ℝ×ℝ)→L[ℝ]ℝ := if swap then ContinuousLinearMap.snd ℝ ℝ ℝ else ContinuousLinearMap.fst ℝ ℝ ℝ
  let B : (ℝ×ℝ)→L[ℝ]ℝ := if swap then ContinuousLinearMap.fst ℝ ℝ ℝ else ContinuousLinearMap.snd ℝ ℝ ℝ
  have hA : OneParamChartAnalyticExprDot C' (U∘A) 0 :=
    intrinsicChartExpr_pullback_zero_dot C'
      (show OneParamChartAnalyticExprDot C' U 0 from ⟨hU.identity,hU.continuous.continuousAt,hU.analytic⟩) A
  have hB : OneParamChartAnalyticExprDot C' (V∘B) 0 :=
    intrinsicChartExpr_pullback_zero_dot C'
      (show OneParamChartAnalyticExprDot C' V 0 from ⟨hV.identity,hV.continuous.continuousAt,hV.analytic⟩) B
  have hP := oneParamChartExpr_mul_dot C' (oneParamChartExpr_mul_dot C' hB hA) hB
  have he : (fun p=>(V∘B) p*(U∘A) p*(V∘B) p)=intrinsicStreetOriginalSignedAtomDot X Y swap false := by
    funext p
    cases swap <;> simp [U,V,A,B,intrinsicStreetOriginalSignedAtomDot,intrinsicSignedSymmetricAffineAtomDot]
  have hi : (fun p=>((V∘B) p*(U∘A) p*(V∘B) p)⁻¹)=intrinsicStreetOriginalSignedAtomDot X Y swap true := by
    funext p
    cases swap <;> simp [U,V,A,B,intrinsicStreetOriginalSignedAtomDot,intrinsicSignedSymmetricAffineAtomDot]
  cases inverse
  · rw [he] at hP
    exact hP
  · have hI := oneParamChartExpr_inv_dot C' hP
    rw [hi] at hI
    exact hI

theorem intrinsicStreetOriginalSignedAtom_actual_eq_dot {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (X Y : ℝ→G)
    (swap inverse : Bool) (r : ℝ) (i : MaskIndex) (p : ℝ×ℝ) :
    intrinsicStreetAugmentDot
      (generalStreetSignedGroupDot (paperStreetActualProductCurveDot X Y swap) r inverse i p)=
      intrinsicStreetOriginalSignedAtomDot X Y swap inverse (maskArgs r i p) := by
  rw [intrinsicStreetAugmented_signedAtom_dot]
  cases inverse <;> simp [intrinsicStreetOriginalSignedAtomDot,intrinsicSignedSymmetricAffineAtomDot,
    intrinsicContractedSignedCurveDot,mul_inv_rev,mul_assoc]

abbrev IntrinsicStreetMovingLeafTimeDot (n : ℕ) :=
  (Fin 5→ℝ×ℝ)×(ReserveScalarIndexDot n→ℝ)

def intrinsicStreetOriginalMotionExprDot {n : ℕ} (X Y : ℝ→G) (swap flip : Bool)
    (z : IntrinsicStreetMovingLeafTimeDot n) : IntrinsicStreetAugmentedGroupDot G :=
  let A0 := intrinsicStreetOriginalSignedAtomDot X Y swap (!flip) (z.1 0)
  let A1 := intrinsicStreetOriginalSignedAtomDot X Y swap (!flip) (z.1 1)
  let D := intrinsicStreetOriginalSignedAtomDot X Y swap flip (z.1 2)*
    intrinsicStreetOriginalSignedAtomDot X Y swap (!flip) (z.1 3)*
    intrinsicStreetOriginalSignedAtomDot X Y swap flip (z.1 4)
  D⁻¹*A0⁻¹*A1*D

def intrinsicStreetOriginalInnerExprDot {n : ℕ} (X Y : ℝ→G) (swap flip : Bool)
    (z : IntrinsicStreetMovingLeafTimeDot n) : IntrinsicStreetAugmentedGroupDot G :=
  intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y swap flip)
    (paperStreetScalarInnerWordDot n swap) z.2

/-- Actual finite leaf-time expressions for the literal motion
and inner word both pass through identity at the zero leaf
array. The actual chart product/inverse germs give their
joint neighborhood, including genuine insertion maps. -/
theorem intrinsicStreetOriginalMovingPair_commonCollar_dot {n : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    ∃ R : ℝ,0<R ∧ ∀ swap flip (z : IntrinsicStreetMovingLeafTimeDot n),‖z‖<R →
      OneParamActualEndpointPairAtDot (intrinsicTwoCenterProductChartDot C)
        (intrinsicStreetOriginalMotionExprDot X Y swap flip)
        (intrinsicStreetOriginalInnerExprDot X Y swap flip) z := by
  classical
  let C' := intrinsicTwoCenterProductChartDot C
  let T := IntrinsicStreetMovingLeafTimeDot n
  have hAtom (swap inverse : Bool) (k : Fin 5) :
      OneParamChartAnalyticExprDot C'
        (fun z : T=>intrinsicStreetOriginalSignedAtomDot X Y swap inverse (z.1 k)) 0 := by
    let L : T→L[ℝ](ℝ×ℝ) := (ContinuousLinearMap.proj k).comp
      (ContinuousLinearMap.fst ℝ (Fin 5→ℝ×ℝ) (ReserveScalarIndexDot n→ℝ))
    exact intrinsicChartExpr_pullback_zero_dot C'
      (intrinsicStreetOriginalSignedAtom_expr_dot C X Y hX hY swap inverse) L
  have hMotion (swap flip : Bool) :
      OneParamChartAnalyticExprDot C' (intrinsicStreetOriginalMotionExprDot X Y swap flip : T→_) 0 := by
    have hD := oneParamChartExpr_mul_dot C'
      (oneParamChartExpr_mul_dot C' (hAtom swap flip 2) (hAtom swap (!flip) 3))
      (hAtom swap flip 4)
    exact oneParamChartExpr_mul_dot C'
      (oneParamChartExpr_mul_dot C' (oneParamChartExpr_mul_dot C'
        (oneParamChartExpr_inv_dot C' hD)
        (oneParamChartExpr_inv_dot C' (hAtom swap (!flip) 0))) (hAtom swap (!flip) 1)) hD
  have hWord (swap flip : Bool) :
      OneParamChartAnalyticExprDot C' (intrinsicStreetOriginalInnerExprDot X Y swap flip : T→_) 0 :=
    intrinsicChartExpr_pullback_zero_dot C'
      (intrinsicRankOriginalSignedWord_expr_dot C X Y hX hY swap flip
        (paperStreetScalarInnerWordDot n swap))
      (ContinuousLinearMap.snd ℝ (Fin 5→ℝ×ℝ) (ReserveScalarIndexDot n→ℝ))
  have h (p : Bool×Bool) : ∀ᶠ z : T in 𝓝 0,OneParamActualEndpointPairAtDot C'
      (intrinsicStreetOriginalMotionExprDot X Y p.1 p.2)
      (intrinsicStreetOriginalInnerExprDot X Y p.1 p.2) z :=
    oneParamActualEndpointPair_eventually_dot C' (hMotion p.1 p.2) (hWord p.1 p.2)
  have hAll : ∀ᶠ z : T in 𝓝 0,∀ p∈(Finset.univ : Finset (Bool×Bool)),
      OneParamActualEndpointPairAtDot C' (intrinsicStreetOriginalMotionExprDot X Y p.1 p.2)
        (intrinsicStreetOriginalInnerExprDot X Y p.1 p.2) z :=
    (Filter.eventually_all_finset Finset.univ).mpr (fun p _=>h p)
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨R,hR,?_⟩
  intro swap flip z hz
  exact hB (by simpa only [Metric.mem_ball,dist_zero_right] using hz) (swap,flip) (Finset.mem_univ _)

def intrinsicStreetOuterOriginalTimesDot (r : ℝ) (i j : MaskIndex)
    (axis : Bool) (z : ReservedOtherParamDot) (t s : ℝ) : Fin 5→ℝ×ℝ :=
  Fin.cons (maskArgs r i (reserveFinePairDot axis z.2 0))
    (Fin.cons (maskArgs r i (reserveFinePairDot axis z.2 (s*t)))
      (fun k : Fin 3=>maskArgs r (paperStreetBlockMaskDot i j k.succ) (z.1 k)))

theorem intrinsicStreetOuterOriginalTimes_analytic_dot (r : ℝ) (i j : MaskIndex)
    (axis : Bool) (z : ReservedOtherParamDot) (t s : ℝ) :
    AnalyticAt ℝ (intrinsicStreetOuterOriginalTimesDot r i j axis z t) s := by
  let A := intrinsicStreetOuterOriginalTimesDot r i j axis z t
  have he : A=(fun u=>A 0+u•(A 1-A 0)) := by
    funext u k
    cases k using Fin.cases
    · simp [A,intrinsicStreetOuterOriginalTimesDot]
    · rename_i k
      cases k using Fin.cases
      · cases axis <;>
          simp [A,intrinsicStreetOuterOriginalTimesDot,reserveFinePairDot,maskArgs] <;> ring
      · simp [A,intrinsicStreetOuterOriginalTimesDot]
  change AnalyticAt ℝ A s
  rw [he]
  exact analyticAt_const.add (analyticAt_id.smul analyticAt_const)

theorem intrinsicStreetMaskArgs_norm_dot {r : ℝ} (hr : 0<r) (i : MaskIndex) (p : ℝ×ℝ) :
    ‖maskArgs r i p‖≤r*‖p‖ := by
  have hx := paperStreetCurvePhysicalScale_pos_le_dot hr i false true
  have hy := paperStreetCurvePhysicalScale_pos_le_dot hr i false false
  change max ‖paperStreetCurvePhysicalScaleDot r i false true*p.1‖
    ‖paperStreetCurvePhysicalScaleDot r i false false*p.2‖≤r*‖p‖
  apply max_le
  · rw [norm_mul,Real.norm_eq_abs,abs_of_pos hx.1]
    exact mul_le_mul hx.2 (norm_fst_le p) (norm_nonneg _) hr.le
  · rw [norm_mul,Real.norm_eq_abs,abs_of_pos hy.1]
    exact mul_le_mul hy.2 (norm_snd_le p) (norm_nonneg _) hr.le

theorem intrinsicStreetOuterOriginalTimes_norm_dot {r : ℝ} (hr : 0<r) (i j : MaskIndex)
    (axis : Bool) (z : ReservedOtherParamDot) (t s : ℝ)
    (hz : ‖z‖≤3) (ht : |t|≤3) (hs : |s|≤2) :
    ‖intrinsicStreetOuterOriginalTimesDot r i j axis z t s‖≤6*r := by
  have hz₂ : ‖z.2‖≤3 := (norm_snd_le z).trans hz
  have hz₁ (k : Fin 3) : ‖z.1 k‖≤3 :=
    (norm_le_pi_norm z.1 k).trans ((norm_fst_le z).trans hz)
  have hMove : ‖s*t‖≤6 := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul hs ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hPair (u : ℝ) (hu : ‖u‖≤6) : ‖reserveFinePairDot axis z.2 u‖≤6 := by
    cases axis
    · exact max_le hu (hz₂.trans (by norm_num))
    · exact max_le (hz₂.trans (by norm_num)) hu
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0≤6*r)).mpr
  intro k
  fin_cases k
  · have h := intrinsicStreetMaskArgs_norm_dot hr i (reserveFinePairDot axis z.2 0)
    exact h.trans ((mul_le_mul_of_nonneg_left (hPair 0 (by simp)) hr.le).trans_eq (mul_comm r 6))
  · have h := intrinsicStreetMaskArgs_norm_dot hr i (reserveFinePairDot axis z.2 (s*t))
    exact h.trans ((mul_le_mul_of_nonneg_left (hPair _ hMove) hr.le).trans_eq (mul_comm r 6))
  · have h := intrinsicStreetMaskArgs_norm_dot hr (paperStreetBlockMaskDot i j (0:Fin 3).succ) (z.1 0)
    exact h.trans ((mul_le_mul_of_nonneg_left ((hz₁ 0).trans (by norm_num)) hr.le).trans_eq (mul_comm r 6))
  · have h := intrinsicStreetMaskArgs_norm_dot hr (paperStreetBlockMaskDot i j (1:Fin 3).succ) (z.1 1)
    exact h.trans ((mul_le_mul_of_nonneg_left ((hz₁ 1).trans (by norm_num)) hr.le).trans_eq (mul_comm r 6))
  · have h := intrinsicStreetMaskArgs_norm_dot hr (paperStreetBlockMaskDot i j (2:Fin 3).succ) (z.1 2)
    exact h.trans ((mul_le_mul_of_nonneg_left ((hz₁ 2).trans (by norm_num)) hr.le).trans_eq (mul_comm r 6))

def intrinsicStreetMovingPhysicalLeafMapDot (n : ℕ) (r : ℝ) (i j : MaskIndex)
    (axis : Bool) (z : ReservedOtherParamDot) (t : ℝ)
    (x : ℝ×(Fin n→GeneralStreetBlockParamDot)) : IntrinsicStreetMovingLeafTimeDot n :=
  (intrinsicStreetOuterOriginalTimesDot r i j axis z t x.1,
    intrinsicRankPhysicalTimeMapDot n r i j x.2)

theorem intrinsicStreetMovingPhysicalLeafMap_analytic_dot {n : ℕ} (r : ℝ) (i j : MaskIndex)
    (axis : Bool) (z : ReservedOtherParamDot) (t : ℝ) (x : ℝ×(Fin n→GeneralStreetBlockParamDot)) :
    AnalyticAt ℝ (intrinsicStreetMovingPhysicalLeafMapDot n r i j axis z t) x :=
  ((intrinsicStreetOuterOriginalTimes_analytic_dot r i j axis z t x.1).comp analyticAt_fst).prod
    (((intrinsicRankPhysicalTimeMapDot n r i j).analyticAt x.2).comp analyticAt_snd)

theorem intrinsicStreetOriginalMotion_physical_eq_dot {n : ℕ} (X Y : ℝ→G)
    (swap flip axis : Bool) (r : ℝ) (i j : MaskIndex) (z : ReservedOtherParamDot) (t : ℝ)
    (x : ℝ×(Fin n→GeneralStreetBlockParamDot)) :
    intrinsicStreetOriginalMotionExprDot X Y swap flip (intrinsicStreetMovingPhysicalLeafMapDot n r i j axis z t x)=
      intrinsicStreetAugmentDot (generalStreetActualReserveMotionDot
        (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t x.1) := by
  let g := paperStreetActualProductCurveDot X Y swap
  have hD : intrinsicStreetAugmentDot (generalStreetReserveSuffixDot g r i j flip z.1)=
      intrinsicStreetOriginalSignedAtomDot X Y swap flip (maskArgs r j (z.1 0))*
      intrinsicStreetOriginalSignedAtomDot X Y swap (!flip) (maskArgs r j (z.1 1))*
      intrinsicStreetOriginalSignedAtomDot X Y swap flip (maskArgs r i (z.1 2)) := by
    simp [generalStreetReserveSuffixDot,intrinsicStreetAugmented_orderedGroup_dot,
      List.ofFn_succ,paperStreetBlockGroupFamily_literal_dot,paperStreetBlockMaskDot,paperStreetBlockForwardDot,
      g,intrinsicStreetOriginalSignedAtom_actual_eq_dot,mul_assoc]
  simp [intrinsicStreetOriginalMotionExprDot,intrinsicStreetMovingPhysicalLeafMapDot,
    intrinsicStreetOuterOriginalTimesDot,paperStreetBlockMaskDot,generalStreetActualReserveMotionDot,
    generalStreetReserveMotionDot,generalStreetReserveAtomDot,g,intrinsicStreetAugment_mul_dot,
    intrinsicStreetAugment_inv_dot,hD,intrinsicStreetOriginalSignedAtom_actual_eq_dot,mul_assoc]
  rfl

/-- Actual local endpoint/insertion collar on the entire
open time×physical parameter collar. All physical parameters
are still the original coordinates. The finite original
word count is fixed before the common physical radius.
No adapted frame or mesh enters this true chart choice. -/
theorem intrinsicStreetActualMovingEndpoint_commonCollar_dot {n : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    ∃ r₀ : ℝ,0<r₀ ∧ ∀ swap flip axis (r : ℝ),0<r → r≤r₀→∀ (i j : MaskIndex)
      (z : ReservedOtherParamDot) (t : ℝ),‖z‖≤3→|t|≤3→
      ∀ x∈intrinsicMovingOpenDomainDot (Fin n→GeneralStreetBlockParamDot),
      OneParamActualEndpointPairAtDot (intrinsicTwoCenterProductChartDot C)
        (fun y : ℝ×(Fin n→GeneralStreetBlockParamDot)=>intrinsicStreetAugmentDot
          (generalStreetActualReserveMotionDot (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t y.1))
        (fun y=>intrinsicRankPhysicalWordDot X Y swap r i j flip y.2) x := by
  obtain ⟨R,hR,hCollar⟩ := intrinsicStreetOriginalMovingPair_commonCollar_dot (n:=n) C X Y hX hY
  refine ⟨R/8,by positivity,?_⟩
  intro swap flip axis r hr hrR i j z t hz ht x hx
  let L := intrinsicStreetMovingPhysicalLeafMapDot n r i j axis z t
  change x.1∈Ioo (-2:ℝ) 2 ∧ x.2∈ball (0:Fin n→GeneralStreetBlockParamDot) 4 at hx
  have hs : |x.1|≤2 := (abs_lt.mpr hx.1).le
  have hxn : ‖x.2‖≤4 := by
    simpa only [dist_zero_right] using (Metric.mem_ball.mp hx.2).le
  have hL : ‖L x‖<R := by
    have hA := intrinsicStreetOuterOriginalTimes_norm_dot hr i j axis z t x.1 hz ht hs
    have hW := (intrinsicRankPhysicalTimeMap_norm_dot hr i j x.2).trans
      (mul_le_mul_of_nonneg_left hxn hr.le)
    change max ‖intrinsicStreetOuterOriginalTimesDot r i j axis z t x.1‖
      ‖intrinsicRankPhysicalTimeMapDot n r i j x.2‖<R
    apply max_lt_iff.mpr
    exact ⟨hA.trans_lt (by linarith),hW.trans_lt (by linarith)⟩
  have hPair := oneParamActualEndpointPairAt_comp_dot (intrinsicTwoCenterProductChartDot C)
    (hCollar swap flip (L x) hL) (intrinsicStreetMovingPhysicalLeafMap_analytic_dot r i j axis z t x)
  have heA : (intrinsicStreetOriginalMotionExprDot X Y swap flip) ∘ L=fun y=>
      intrinsicStreetAugmentDot (generalStreetActualReserveMotionDot
        (paperStreetActualProductCurveDot X Y swap) r i j flip axis z t y.1) := by
    funext y
    exact intrinsicStreetOriginalMotion_physical_eq_dot X Y swap flip axis r i j z t y
  have heW : (intrinsicStreetOriginalInnerExprDot X Y swap flip) ∘ L=fun y=>
      intrinsicRankPhysicalWordDot X Y swap r i j flip y.2 := by
    funext y
    exact (intrinsicRankPhysicalWord_originalTime_eq_dot X Y swap r i j flip y.2).symm
  rwa [heA,heW] at hPair

#print axioms intrinsicChartExpr_pullback_zero_dot
#print axioms intrinsicStreetOriginalSignedAtom_expr_dot
#print axioms intrinsicStreetOriginalSignedAtom_actual_eq_dot
#print axioms intrinsicStreetOriginalMovingPair_commonCollar_dot
#print axioms intrinsicStreetOuterOriginalTimes_analytic_dot
#print axioms intrinsicStreetMaskArgs_norm_dot
#print axioms intrinsicStreetOuterOriginalTimes_norm_dot
#print axioms intrinsicStreetMovingPhysicalLeafMap_analytic_dot
#print axioms intrinsicStreetOriginalMotion_physical_eq_dot
#print axioms intrinsicStreetActualMovingEndpoint_commonCollar_dot
end Wigner.Supplement51.Parametric
