module

public import WignerSupplementActualIntrinsicTwoAxisPhysicalFrameCaseDot
public import WignerSupplementActualIntrinsicStreetSignedFieldReceiptsDot
public import WignerSupplementActualIntrinsicTwoAxisUniformSampledRankDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Metric Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Flandrin.Graph
open scoped Topology ContDiff BigOperators Matrix

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Actual intrinsic two-axis canonical full Gram, for a fixed
physical coordinate order and the already constructively selected
finite original graded generators of its actual augmented group.

The genuine half/pure families are constructed ONCE. Their
true uniform coefficient fields and actual sampled group rank
are retained together. The signed receipt uses the same chosen
frames, not another maximal coordinate family. A radius for the
actual fixed-count physical chart word and s,D,K for signed
analytic arrays precede every numerical mesh and physical index.
For ANY later positive clock τ≤s/8, a common small h gives
positive full actual canonical right-column Gram.

All literal physical frame cases are realized at the two actual
coarser scales divided by τ whenever r≤τρ and r≤r₀.
There is no assumed analytic word rank, physical differentiation,
or physical entry cap, no faithful matrix model, no limit group.
The remaining geometry and scalar receivers use these same
actual frame cases, coefficient receipts, and true fields. -/
theorem intrinsicActualStreetFixedOrder_uniformCanonicalGram_dot {m : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y)
    (swapped : Bool) :
    let C' := intrinsicTwoCenterProductChartDot C
    let X' := intrinsicStreetAugmentedFirstCurveDot X swapped
    let Y' := intrinsicStreetAugmentedHalfCurveDot Y swapped
    letI : LieRing (E×(ℝ×ℝ)) := intrinsicChartLieRingDot C'
    letI : LieAlgebra ℝ (E×(ℝ×ℝ)) := intrinsicChartLieAlgebraDot C'
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C' X' Y')
    let U := fun k=>W k 0
    let V := fun k=>W 0 k
    let P := paperGeneratedPureLieDot U V
    ∀ q : (E×(ℝ×ℝ))→ₗ[ℝ]P,(∀ z : P,q (z:E×(ℝ×ℝ))=z)→
      ∀ b : Module.Basis (Fin m) ℝ P,∀ S : Finset PureBigradedBracketWordDot,
        let v := fun k : S=>paperGeneratedPureWordDot U V k
        let deg := fun k : S=>pureWordDegreeDot k
        let N := ∑ k ∈ S, ((pureWordDegreeDot k).1+(pureWordDegreeDot k).2)
        (∀ i j,weightedDownspanDot ℝ (paperGeneratedPureWordDot U V) pureWordDegreeDot i j =
          weightedDownspanDot ℝ v deg i j) →
        gradedUniformFrameTailBoundDot b v deg →
        ∀ ρ B : ℝ,0<ρ→ρ≤1→0≤B →
        (∀ δ η : ℝ,0<δ→δ≤ρ→0<η→η≤ρ→
          ∃ pick : Fin m→S,gradedIsMaxFrameDot b (gradedScaledWordDot v deg δ η) pick ∧
            (gradedFrameMatrixDot b (gradedScaledWordDot v deg δ η) pick).det≠0 ∧
            ∀ i j l : Fin m,|gradedFrameCoordDot b (gradedScaledWordDot v deg δ η) pick
              (⁅gradedScaledWordDot v deg δ η (pick i),gradedScaledWordDot v deg δ η (pick j)⁆) l|≤B) →
        let F := PaperAdmissibleScaledFrameDot b v deg ρ B
        let bF := fun f : F=>paperAdmissibleFrameBasisDot b v deg f
        let Z := fun (f : F) half axis=>intrinsicSelectedHalfOrPureCurveDot X' Y' f.δ f.η half axis
        let Fam := F×Bool×Bool
        let Left := fun p : Fam=>intrinsicActualBasisLeftBodyDot C' (bF p.1) q (Z p.1 p.2.1 p.2.2)
        let Rad := fun p : Fam=>intrinsicActualBasisRadialBodyDot C' (bF p.1) q (Z p.1 p.2.1 p.2.2)
        let Inv := fun p : Fam=>intrinsicActualBasisInverseAdjointDot C' P.toSubmodule (bF p.1) q (Z p.1 p.2.1 p.2.2)
        let Fwd := fun p : Fam=>intrinsicActualBasisForwardAdjointDot C' P.toSubmodule (bF p.1) q (Z p.1 p.2.1 p.2.2)
        ∃ rField s D K r₀ : ℝ,0<rField ∧ 0<s ∧ s≤rField ∧ 0≤D ∧ 1≤K ∧ 2*s≤K⁻¹ ∧ 0<r₀ ∧
          (∀ f h a,IntrinsicGeneratedCurveDataDot C' P.toSubmodule (Z f h a)) ∧
          (∀ f h a t,t∈Ioo (-rField) rField→IntrinsicActualLocalCurvePointDot C' P.toSubmodule (Z f h a) t) ∧
          IntrinsicUniformAnalyticFieldDot Left rField ∧ IntrinsicUniformAnalyticFieldDot Rad rField ∧
          IntrinsicUniformAnalyticFieldDot Inv rField ∧ IntrinsicUniformAnalyticFieldDot Fwd rField ∧
          ∀ τ : ℝ,0<τ→τ≤s/8→
            ∃ h c : ℝ,0<h ∧ h≤1 ∧ h*((N+1:ℕ):ℝ)≤τ ∧ 0<c ∧ 0<min r₀ (τ*ρ) ∧
              let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
              let Q := IntrinsicRankPhysicalFrameCaseDot (fun f : F=>f.δ) (fun f : F=>f.η) swapped τ r₀
              (∀ (r : ℝ) (i j : MaskIndex) (flip : Bool),0<r → r ≤ r₀ → r ≤ τ*ρ→
                ∃ p : Q,p.r=r ∧ p.i=i ∧ p.j=j ∧ p.flip=flip) ∧
              ∀ p : Q,
                let Zk := fun k : ReserveScalarIndexDot n=>Z p.frame true (paperStreetScalarIsXDot swapped k.2.2)
                let bk := fun k : ReserveScalarIndexDot n=>paperStreetBlockForwardDot p.flip k.2.1
                let ak := fun k : ReserveScalarIndexDot n=>paperStreetNormalizedLetterRatioDot p.r p.i p.j swapped k
                let p₀ := sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) swapped
                  (h/τ) p.r p.i p.j p.flip 0
                let M := intrinsicStreetActualPhysicalWordMatrixDot C' P.toSubmodule (bF p.frame) q
                  Zk bk ak swapped τ p₀
                intrinsicRankPhysicalWordDot X Y swapped p.r p.i p.j p.flip p₀=1 ∧
                ‖p₀‖≤1 ∧ c≤(M*Mᴴ).det ∧
                (∀ k,Continuous (Zk k)) ∧
                (∀ k t,t∈Ioo (-s) s→IntrinsicActualLocalCurvePointDot C' P.toSubmodule (Zk k) (ak k*t)) ∧
                (∀ k n,
                  ‖ordinaryTaylorCoeffDot (intrinsicContractedAdjointFieldDot C' P.toSubmodule (bF p.frame) q
                    (Zk k) (bk k) (ak k)) n‖≤D*K^n ∧
                  ‖ordinaryTaylorCoeffDot (intrinsicContractedRightFieldDot C' P.toSubmodule (bF p.frame) q
                    (Zk k) (bk k) (ak k)) n‖≤D*K^n) ∧
                ∀ k t,t∈Ioo (-s) s →
                  let A := intrinsicContractedAdjointFieldDot C' P.toSubmodule (bF p.frame) q (Zk k) (bk k) (ak k)
                  let w := intrinsicContractedRightFieldDot C' P.toSubmodule (bF p.frame) q (Zk k) (bk k) (ak k)
                  AnalyticAt ℝ A t ∧ AnalyticAt ℝ w t ∧
                  (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot A)).sum t=A t ∧
                  (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot w)).sum t=w t := by
  let C' := intrinsicTwoCenterProductChartDot C
  let X' := intrinsicStreetAugmentedFirstCurveDot X swapped
  let Y' := intrinsicStreetAugmentedHalfCurveDot Y swapped
  let : LieRing (E×(ℝ×ℝ)) := intrinsicChartLieRingDot C'
  let : LieAlgebra ℝ (E×(ℝ×ℝ)) := intrinsicChartLieAlgebraDot C'
  dsimp only
  intro q hq b S hDown hTail ρ B hρ hρ₁ hB hFrame
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C' X' Y')
  let U := fun k=>W k 0
  let V := fun k=>W 0 k
  let P := paperGeneratedPureLieDot U V
  let v := fun k : S=>paperGeneratedPureWordDot U V k
  let deg := fun k : S=>pureWordDegreeDot k
  let N := ∑ k ∈ S, ((pureWordDegreeDot k).1+(pureWordDegreeDot k).2)
  let F := PaperAdmissibleScaledFrameDot b v deg ρ B
  let bF := fun f : F=>paperAdmissibleFrameBasisDot b v deg f
  let Z := fun (f : F) half axis=>intrinsicSelectedHalfOrPureCurveDot X' Y' f.δ f.η half axis
  let Fam := F×Bool×Bool
  let Left := fun p : Fam=>intrinsicActualBasisLeftBodyDot C' (bF p.1) q (Z p.1 p.2.1 p.2.2)
  let Inv := fun p : Fam=>intrinsicActualBasisInverseAdjointDot C' P.toSubmodule (bF p.1) q (Z p.1 p.2.1 p.2.2)
  let Fwd := fun p : Fam=>intrinsicActualBasisForwardAdjointDot C' P.toSubmodule (bF p.1) q (Z p.1 p.2.1 p.2.2)
  have hX' : PaperAnalyticGroupCurveDot C' X' := intrinsicStreetAugmentedFirstCurve_analytic_dot C X hX swapped
  have hY' : PaperAnalyticGroupCurveDot C' Y' := intrinsicStreetAugmentedHalfCurve_analytic_dot C Y hY swapped
  obtain ⟨rField,hrField,hData,hLocal,hLeft,hRad,hInv,hFwd,_hFormal,h₀,hh₀,hh₀₁,_hhR,hGood⟩ :=
    intrinsicActualHalfAndPure_uniformSampledRank_dot C' X' Y' hX' hY' q hq b S hDown hTail ρ B hρ₁ hB
  obtain ⟨s,D,K,hs,hsr,hD,hK,hSK,hSigned⟩ :=
    intrinsicActualHalfAndPure_physicalSignedReceipts_dot C' (fun _ : F=>P.toSubmodule) bF
      (fun _ : F=>q) Z rField hrField
      (fun f h a=>hData (f,h,a)) (fun f h a t ht=>hLocal (f,h,a) t ht) hLeft hFwd hInv
  obtain ⟨r₀,hr₀,hPhysical⟩ := intrinsicRankPhysicalCanonicalGram_of_actualFieldReceipts_dot
    (m:=m) (N:=N) C X Y hX hY
  refine ⟨rField,s,D,K,r₀,hrField,hs,hsr,hD,hK,hSK,hr₀,
    (fun f h a=>hData (f,h,a)),(fun f h a t ht=>hLocal (f,h,a) t ht),
    hLeft,hRad,hInv,hFwd,?_⟩
  intro τ hτ hτs
  let h := min h₀ (τ/((N+1:ℕ):ℝ))
  have hh : 0<h := lt_min hh₀ (div_pos hτ (by positivity))
  have hh₁ : h≤1 := (min_le_left _ _).trans hh₀₁
  have hhτ : h*((N+1:ℕ):ℝ)≤τ := by
    exact (le_div_iff₀ (by positivity : 0<((N+1:ℕ):ℝ))).mp (min_le_right _ _)
  have h4τ : 4*τ<s := by linarith
  obtain ⟨c,hc,hRank,hLoop⟩ := hGood h hh (min_le_left _ _)
  let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
  let Q := IntrinsicRankPhysicalFrameCaseDot (fun f : F=>f.δ) (fun f : F=>f.η) swapped τ r₀
  let Zk := fun (p : Q) (k : ReserveScalarIndexDot n)=>Z p.frame true (paperStreetScalarIsXDot swapped k.2.2)
  let bk := fun (p : Q) (k : ReserveScalarIndexDot n)=>paperStreetBlockForwardDot p.flip k.2.1
  let ak := fun (p : Q) (k : ReserveScalarIndexDot n)=>paperStreetNormalizedLetterRatioDot p.r p.i p.j swapped k
  let p₀ := fun p : Q=>sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) swapped (h/τ) p.r p.i p.j p.flip 0
  have hMesh : (h/τ)*((N+1:ℕ):ℝ)≤1 := by
    calc
      _=(h*((N+1:ℕ):ℝ))/τ := by ring
      _≤τ/τ := div_le_div_of_nonneg_right hhτ hτ.le
      _=1 := div_self hτ.ne'
  have hP₀ (p : Q) : ‖p₀ p‖≤1 :=
    (sampled_ordered_common_reserve_base_norm_dot (d:=m) (N:=N) swapped (h/τ) p.r p.i p.j p.flip
      (div_nonneg hh.le hτ.le)).trans hMesh
  have hBall (p : Q) : p₀ p∈ball (0:Fin n→GeneralStreetBlockParamDot) 4 := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (hP₀ p).trans_lt (by norm_num)
  have hδ (p : Q) : p.frame.δ=
      sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped true) p.r p.i p.j/τ := by
    rw [p.hδ]
    cases swapped <;> rfl
  have hη (p : Q) : p.frame.η=
      sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) p.r p.i p.j/τ := by
    rw [p.hη]
    cases swapped <;> rfl
  have hPure (p : Q) :
      Z p.frame false=
        intrinsicSelectedPureCurveDot X' Y' (sampledCoarseAxisScaleDot
          (sampledPhysicalOrderAxisDot swapped true) p.r p.i p.j/τ)
          (sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot swapped false) p.r p.i p.j/τ) := by
    change intrinsicSelectedPureCurveDot X' Y' p.frame.δ p.frame.η=_
    rw [hδ p,hη p]
  have hHalf (p : Q) :
      Z p.frame true=
        intrinsicSelectedHalfCurveDot X' Y' (paperStreetCurveCoarseScaleDot p.r p.i p.j swapped true/τ)
          (paperStreetCurveCoarseScaleDot p.r p.i p.j swapped false/τ) := by
    change intrinsicSelectedHalfCurveDot X' Y' p.frame.δ p.frame.η=_
    rw [p.hδ,p.hη]
  dsimp only [X', Y'] at hPure hHalf
  have hSigned' (p : Q) := hSigned n p.frame swapped p.r p.hr p.i p.j p.flip
  obtain ⟨c',hc',hFull⟩ := hPhysical τ h c s D K hτ hh hhτ hc h4τ hD hK hSK
    (fun _ : Q=>swapped) (fun p=>p.r) (fun p=>p.i) (fun p=>p.j) (fun p=>p.flip)
    (fun _ : Q=>P.toSubmodule) (fun p=>bF p.frame) (fun _ : Q=>q)
    (fun _=>hq) (fun p=>⟨p.hr,p.hr₀⟩)
    (by
      intro p k
      simpa only [←hPure p] using! (hLoop p.frame k).2)
    (by
      intro p
      simpa only [←hPure p] using! hRank p.frame)
    (by
      intro p k
      simpa only [←hHalf p] using! (hSigned' p).1 k)
    (by
      intro p k
      have ht : paperStreetDilatedScalarCoordinatesDot n τ (p₀ p) k∈Ioo (-s) s :=
        abs_lt.mp (paperStreetCoefficientArgument_ballFour_dot τ s hτ h4τ (p₀ p) (hBall p) k)
      simpa only [←hHalf p] using! (hSigned' p).2.1 k _ ht)
    (by
      intro p k l
      simpa only [←hHalf p] using! (hSigned' p).2.2.1 k l)
    (by
      intro p k t ht
      simpa only [←hHalf p] using! ((hSigned' p).2.2.2 k t ht).2.2)
  refine ⟨h,c',hh,hh₁,hhτ,hc',lt_min hr₀ (mul_pos hτ hρ),?_,?_⟩
  · intro r i j flip hr hr₀' hrρ
    exact intrinsicRankPhysicalFrameCase_exists_dot b v deg ρ B hFrame swapped hτ hr hr₀' hrρ i j flip
  · intro p
    obtain ⟨hOne,hNorm,hGram⟩ := hFull p
    refine ⟨hOne,hNorm,?_,(hSigned' p).1,(hSigned' p).2.1,
      (hSigned' p).2.2.1,(hSigned' p).2.2.2⟩
    simpa only [←hHalf p] using! hGram

#print axioms intrinsicActualStreetFixedOrder_uniformCanonicalGram_dot

end Wigner.Supplement51.Parametric
