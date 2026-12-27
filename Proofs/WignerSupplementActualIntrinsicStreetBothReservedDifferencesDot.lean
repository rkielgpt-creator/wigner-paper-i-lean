module
public import WignerSupplementActualIntrinsicStreetPhysicalMovingGeometryDot
public import WignerSupplementActualIntrinsicStreetFixedOrderCanonicalRankDot
public import WignerSupplementActualSampledReserveFiniteCoarseCasesDot
public import WignerSupplementActualCompactGramFiniteCaseClosureDot

@[expose] public section

/-! Actual arbitrary real analytic local group: the literal
two-axis reserve geometry, compact analytic Gram family, true
positive samples and complete shared moving endpoint geometry
in a single actual selected frame. Fixed physical coordinate
orders are proved independently; no ambient faithful matrix
representation, full-rank ambient assumption or scalar bound
is supplied as a premise. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet Flandrin.Graph
open Set Filter Metric Matrix
open scoped Topology ContDiff BigOperators Matrix

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Exact actual fixed-order reserved difference from the
original two analytic group curves, without a supplied rank,
coefficient bound, faithful matrix model or scalar estimate.
A single actual proper generated Lie algebra and finite
original graded word set determine the admissible frame.
The true signed coefficient radius and all-small sample
constant precede physical chart/base radius and mask scales.
The compact coefficient closure retains true positive samples
in the finitely many actual coarse-flag cases. The original
physical endpoint, canonical slot derivatives and actual fine
reserve speed then realize the exact existing geometry receiver. -/
theorem intrinsicActualStreetFixedOrder_reservedDifference_dot
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y)
    (swap : Bool) :
    GeneralStreetReservedDifferenceInputDot (paperStreetActualProductCurveDot X Y swap) := by
  classical
  let C' := intrinsicTwoCenterProductChartDot C
  let X' := intrinsicStreetAugmentedFirstCurveDot X swap
  let Y' := intrinsicStreetAugmentedHalfCurveDot Y swap
  let : LieRing (E×(ℝ×ℝ)) := intrinsicChartLieRingDot C'
  let : LieAlgebra ℝ (E×(ℝ×ℝ)) := intrinsicChartLieAlgebraDot C'
  let W₀ := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C' X' Y')
  let A₀ := fun k=>W₀ k 0
  let B₀ := fun k=>W₀ 0 k
  let L := paperGeneratedPureLieDot A₀ B₀
  let : FiniteDimensional ℝ L := by change FiniteDimensional ℝ L.toSubmodule; infer_instance
  let d := Module.finrank ℝ L
  let b : Module.Basis (Fin d) ℝ L := Module.finBasis ℝ L
  have hX' : PaperAnalyticGroupCurveDot C' X' := intrinsicStreetAugmentedFirstCurve_analytic_dot C X hX swap
  have hY' : PaperAnalyticGroupCurveDot C' Y' := intrinsicStreetAugmentedHalfCurve_analytic_dot C Y hY swap
  obtain ⟨q,hq,S,hDown,_hTable,hFrame,hTail,ρ,hρ,hρ₁,_hBody,_hJets⟩ :=
    intrinsicActualSymmetricRadialBody_generatedFiniteFrames_dot C' X' Y' hX' hY' 1 le_rfl b
  let v := fun k : S=>paperGeneratedPureWordDot A₀ B₀ k
  let deg := fun k : S=>pureWordDegreeDot k
  let N := ∑ k ∈ S, ((pureWordDegreeDot k).1+(pureWordDegreeDot k).2)
  obtain ⟨B,hB,hFrames⟩ := hFrame
  have hFrames' (δ η : ℝ) (hδ : 0<δ) (hdρ : δ≤ρ) (hη : 0<η) (heρ : η≤ρ) :
      ∃ pick : Fin d→S,gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick ∧
        (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det≠0 ∧
        ∀ i j l : Fin d,|gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
          (⁅gradedScaledWordDot v deg δ η (pick i),gradedScaledWordDot v deg δ η (pick j)⁆) l|≤B := by
    obtain ⟨pick,hMax,hDet,_,hBr⟩ := hFrames δ η ⟨hδ,hdρ.trans hρ₁⟩ ⟨hη,heρ.trans hρ₁⟩
    exact ⟨pick,hMax,hDet,hBr⟩
  let F := PaperAdmissibleScaledFrameDot b v deg ρ B
  let bF := fun f : F=>paperAdmissibleFrameBasisDot b v deg f
  let Z := fun (f : F) half axis=>intrinsicSelectedHalfOrPureCurveDot X' Y' f.δ f.η half axis
  obtain ⟨rField,s,D,K,r₁,hrField,hs,hsr,hD,hK,hSK,hr₁,hData,hLocal,hLeft,_hRad,hInv,hFwd,hGood⟩ :=
    intrinsicActualStreetFixedOrder_uniformCanonicalGram_dot C X Y hX hY swap q hq b S hDown hTail
      ρ B hρ hρ₁ hB hFrames'
  let e : F×Bool→F×Bool×Bool := fun p=>(p.1,true,p.2)
  obtain ⟨M,hM,hHalfBound⟩ := intrinsicBasisHalfFieldBound_uniform_dot C' (fun _ : F=>L.toSubmodule)
    bF (fun _ : F=>q) (fun f a=>Z f true a) rField
    (fun f a=>hData f true a) (fun f a t ht=>hLocal f true a t ht)
    (hLeft.comp_index_dot e) (hFwd.comp_index_dot e) (hInv.comp_index_dot e)
  let τ := s/8
  have hτ : 0<τ := div_pos hs (by norm_num)
  have hτs : τ≤s/8 := le_rfl
  have h4τ : 4*τ<s := by dsimp [τ]; linarith
  have h4τField : 4*τ<rField := h4τ.trans_le hsr
  obtain ⟨h,c,hh,_hh₁,_hhτ,hc,_hrSmall,hCases,hActual⟩ := hGood τ hτ hτs
  let m := (sampledCommonLiteralLettersDot (d:=d) (N:=N) (h/τ)).length+1
  let J := 2^m-1
  let P := IntrinsicRankPhysicalFrameCaseDot (fun f : F=>f.δ) (fun f : F=>f.η) swap τ r₁
  obtain ⟨r₂,hr₂,hCollar⟩ := intrinsicStreetActualMovingEndpoint_commonCollar_dot (n:=J) C X Y hX hY
  let r₀ := min (min r₁ (τ*ρ)) r₂
  have hr₀ : 0<r₀ := lt_min (lt_min hr₁ (mul_pos hτ hρ)) hr₂
  let Zk := fun (p : P) (k : ReserveScalarIndexDot J)=>Z p.frame true (paperStreetScalarIsXDot swap k.2.2)
  let bk := fun (p : P) (k : ReserveScalarIndexDot J)=>paperStreetBlockForwardDot p.flip k.2.1
  let ak := fun (p : P) (k : ReserveScalarIndexDot J)=>paperStreetNormalizedLetterRatioDot p.r p.i p.j swap k
  let p₀ := fun p : P=>sampledOrderedCommonReserveParamsDot (d:=d) (N:=N) swap
    (h/τ) p.r p.i p.j p.flip 0
  let Θ := PaperWordCoefficientArrayDot (ReserveScalarIndexDot J) (Fin d→ℝ)
  let a := fun p : P=>intrinsicContractedWordCoefficientArrayDot C' L.toSubmodule (bF p.frame) q
    (Zk p) (bk p) (ak p)
  let Box := paperWordCoefficientBoxDot (ReserveScalarIndexDot J) (Fin d→ℝ) D K D K
  let U : Set (Fin J→GeneralStreetBlockParamDot) := ball 0 4
  let W := paperStreetCoefficientFiniteColumnsDot d J swap τ
  let Gram := paperStreetCoefficientFiniteGramDot d J swap τ
  let Wact := fun (p : P) x=>intrinsicStreetActualPhysicalWordMatrixDot C' L.toSubmodule (bF p.frame) q
    (Zk p) (bk p) (ak p) swap τ x
  have hBoxActual (p : P) : a p∈Box :=
    intrinsicContractedWordCoefficientArray_mem_dot C' L.toSubmodule (bF p.frame) q
      (Zk p) (bk p) (ak p) D K (hActual p).2.2.2.2.2.1
  have hp₀ (p : P) : p₀ p∈U := by
    change p₀ p∈ball (0:Fin J→GeneralStreetBlockParamDot) 4
    erw [Metric.mem_ball,dist_zero_right]
    exact (hActual p).2.1.trans_lt (by norm_num)
  have hKU : generalStreetInnerCubeDot J⊆U := closedBall_subset_ball (by norm_num)
  obtain ⟨hBox,hW,hGram,_,_,_⟩ := paperStreetCoefficientFiniteFields_box_dot d J swap τ s D K D K
    hτ h4τ hD hK hD hK hSK hSK
  have hWactual (p : P) (x : Fin J→GeneralStreetBlockParamDot) (hx : x∈U) :
      W (a p) x=paperStreetFiniteSlotMatrixDot (Wact p x) := by
    have hArg (k : ReserveScalarIndexDot J) :
        paperStreetCoefficientArgumentDot J τ k x∈Ioo (-s) s :=
      abs_lt.mp (paperStreetCoefficientArgument_ballFour_dot τ s hτ h4τ x hx k)
    exact intrinsicStreetActualPhysicalWordMatrix_eq_coeff_dot C' L.toSubmodule (bF p.frame) q
      (Zk p) (bk p) (ak p) swap τ x
      (fun k=>((hActual p).2.2.2.2.2.2 k _ (hArg k)).2.2.1)
      (fun k=>((hActual p).2.2.2.2.2.2 k _ (hArg k)).2.2.2)
  have hRank (p : P) : c≤Gram (a p) (p₀ p) := by
    change c≤(W (a p) (p₀ p)*(W (a p) (p₀ p))ᵀ).det
    rw [hWactual p (p₀ p) (hp₀ p),paperStreetCoefficientFiniteFields_actual_gram_dot]
    exact (hActual p).2.2.1
  let caseOf := fun p : P=>sampledReserveCoarseCaseDot p.r p.i p.j p.flip
  have hSame (p p' : P) (he : caseOf p=caseOf p') : p₀ p=p₀ p' :=
    sampledOrderedCommonReserveBase_eq_of_case_dot (d:=d) (N:=N) swap (h/τ)
      p.r p'.r p.i p.j p'.i p'.j p.flip p'.flip he
  obtain ⟨hComp,hKBox,hDclose,hNonzero⟩ := paperCoefficientGram_finiteCase_nonzero_dot
    Gram Box U hBox hGram a caseOf p₀ hBoxActual hp₀ hSame c hc hRank
  let A := closure (Set.range a)
  have hWclose (u : Fin d) (k : Fin (paperStreetSlotCountDot J)) :
      PaperJointDirectionalAnalyticDot (fun θ x=>W θ x u k) A U :=
    paperJointDirectionalAnalytic_monoParameter_dot (hW u k) hKBox
  have hValue (u : Fin d) (k : Fin (paperStreetSlotCountDot J)) :
      ContinuousOn (fun z : Θ×(Fin J→GeneralStreetBlockParamDot)=>W z.1 z.2 u k) (A×ˢU) := by
    have hu := (hWclose u k).jets 0 (0:Fin J→GeneralStreetBlockParamDot)
    unfold paperDirectionalJetDot at hu
    simpa only [iteratedDeriv_zero,zero_smul,add_zero] using! hu
  have hLine (u : Fin d) (k j : Fin (paperStreetSlotCountDot J)) :
      ContinuousOn (fun z : Θ×(Fin J→GeneralStreetBlockParamDot)=>
        deriv (fun t : ℝ=>W z.1 (z.2+t•paperStreetFiniteDirectionDot J j) u k) 0) (A×ˢU) := by
    have hu := (hWclose u k).jets 1 (paperStreetFiniteDirectionDot J j)
    unfold paperDirectionalJetDot at hu
    simpa only [iteratedDeriv_one] using! hu
  apply generalStreetReservedDifference_of_localCompactGeometry_dot
    (Z:=E×(ℝ×ℝ)) (paperStreetActualProductCurveDot X Y swap) r₀ hr₀ m d (paperStreetSlotCountDot J)
    A hComp U isOpen_ball (convex_ball _ _).isPreconnected hKU W Gram (paperStreetFiniteDirectionDot J)
    (paperStreetFiniteDirection_norm_dot J)
    (fun θ hθ u k x hx=>(hWclose u k).analytic θ hθ x hx)
    hValue hLine (fun θ hθ x hx=>hDclose.analytic θ hθ x hx) hNonzero
    (fun j e=>by simpa only [analyticLineDerivativeDot,paperDirectionalJetDot] using! hDclose.jets j e)
    (fun _ _ _ _=>rfl) (6*τ*M^13) (by have hm := zero_le_one.trans hM; positivity)
  intro r hr hrr i j axis flip _hFine z hz t ht
  have hR₁ : r≤r₁ := hrr.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hRρ : r≤τ*ρ := hrr.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hR₂ : r≤r₂ := hrr.trans (min_le_right _ _)
  obtain ⟨p,hpr,hpi,hpj,hpf⟩ := hCases r i j flip hr hR₁ hRρ
  have hpA : a p∈A := subset_closure (Set.mem_range_self p)
  have hZeq : Z p.frame true=intrinsicStreetEnlargedHalfCurveDot X Y swap
      (paperStreetCurveCoarseScaleDot r i j swap true) (paperStreetCurveCoarseScaleDot r i j swap false) τ := by
    change intrinsicSelectedHalfCurveDot X' Y' p.frame.δ p.frame.η=_
    rw [p.hδ,p.hη,hpr,hpi,hpj]; rfl
  have hBound : IntrinsicBasisHalfFieldBoundDot C' L.toSubmodule (bF p.frame) q
      (intrinsicStreetEnlargedHalfCurveDot X Y swap
        (paperStreetCurveCoarseScaleDot r i j swap true) (paperStreetCurveCoarseScaleDot r i j swap false) τ)
      rField M := by rw [←hZeq]; exact hHalfBound p.frame
  have hz₀ : ‖z‖≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz
  have ht₀ : |t|≤3 := by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht
  obtain ⟨Q,V,u,decode,hQ,hDec,hDec₀,hDec₁,hPath,hColumn,hSpeed⟩ :=
    intrinsicStreetActualPhysicalMovingGeometry_dot C X Y hX hY swap axis r hr i j flip z t hz ht
      L.toSubmodule (bF p.frame) q hq τ rField M hτ h4τField hM hBound
      (hCollar swap flip axis r hr hR₂ i j z t hz₀ ht₀)
  refine ⟨a p,hpA,Q,V,u,decode,hQ,hDec,hDec₀,hDec₁,hPath,?_,hSpeed⟩
  intro s hs' x hx k
  rw [hWactual p x (hKU hx)]
  simpa only [Wact,Zk,bk,ak,hZeq,hpr,hpi,hpj,hpf] using hColumn s hs' x hx k

/-- Both literal coordinate orders for arbitrary actual local
analytic-group curves. There is no index transposition or
assumption of a symmetry of the dyadic masks. -/
theorem intrinsicActualStreet_bothReservedDifferences_dot
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    GeneralStreetReservedDifferenceInputDot (paperStreetActualProductCurveDot X Y false) ∧
      GeneralStreetReservedDifferenceInputDot (paperStreetActualProductCurveDot X Y false ∘ Prod.swap) := by
  refine ⟨intrinsicActualStreetFixedOrder_reservedDifference_dot C X Y hX hY false,?_⟩
  rw [←paperStreetActualProductCurve_swap_dot]
  exact intrinsicActualStreetFixedOrder_reservedDifference_dot C X Y hX hY true

#print axioms intrinsicActualStreetFixedOrder_reservedDifference_dot
#print axioms intrinsicActualStreet_bothReservedDifferences_dot
end Wigner.Supplement51.Parametric
