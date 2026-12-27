module

public import WignerSupplementActualIntrinsicTwoAxisPhysicalChartCollarDot
public import WignerSupplementActualIntrinsicStreetPhysicalRightColumnsDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Metric Matrix Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Flandrin.Graph
open scoped Topology ContDiff BigOperators Matrix

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- At the actual sampled identity point, the true chart
Fréchet derivative in held coordinates is exactly the complete
physical normal right-log operator with the actual τ. The
true all-direction group increment theorem supplies the
derivative independently of the special sampled directions.
Equality holds on every direction, hence on every canonical
slot, including repeated occurrences of Y in the literal list. -/
theorem intrinsicRankPhysicalWord_derivative_at_identity_dot {m n : ℕ}
    (X Y : ℝ→G) (swapped : Bool) {r τ : ℝ} (hr : 0<r) (hτ : 0<τ)
    (i j : MaskIndex) (flip : Bool)
    (P : Submodule ℝ (E×(ℝ×ℝ))) (B : Module.Basis (Fin m) ℝ P)
    (q : (E×(ℝ×ℝ))→ₗ[ℝ]P) (hq : ∀ z : P,q (z:E×(ℝ×ℝ))=z)
    (p : Fin n→GeneralStreetBlockParamDot) :
    let C' := intrinsicTwoCenterProductChartDot C
    let W := intrinsicRankPhysicalWordDot X Y swapped r i j flip
    let Z := fun k : ReserveScalarIndexDot n=>
      intrinsicSelectedHalfCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
        (intrinsicStreetAugmentedHalfCurveDot Y swapped)
        (paperStreetCurveCoarseScaleDot r i j swapped true/τ)
        (paperStreetCurveCoarseScaleDot r i j swapped false/τ)
        (paperStreetScalarIsXDot swapped k.2.2)
    let b := fun k : ReserveScalarIndexDot n=>paperStreetBlockForwardDot flip k.2.1
    let a := fun k : ReserveScalarIndexDot n=>paperStreetNormalizedLetterRatioDot r i j swapped k
    W p=1 →
    AnalyticAt ℝ (fun x=>C'.chart (W x)) p →
    (∀ k,Continuous (Z k)) →
    (∀ k,IntrinsicActualLocalCurvePointDot C' P (Z k)
      (a k*(paperStreetDilatedScalarCoordinatesDot n τ p k))) →
    (intrinsicBasisAmbientCoordinateDot B q).comp (fderiv ℝ (fun x=>C'.chart (W x)) p)=
      intrinsicStreetActualPhysicalWordColumnsDot C' P B q Z b a swapped τ p := by
  dsimp only
  intro hW hAna hZ hLoc
  let C' := intrinsicTwoCenterProductChartDot C
  let W := intrinsicRankPhysicalWordDot (n:=n) X Y swapped r i j flip
  let Z := fun k : ReserveScalarIndexDot n=>
    intrinsicSelectedHalfCurveDot (intrinsicStreetAugmentedFirstCurveDot X swapped)
      (intrinsicStreetAugmentedHalfCurveDot Y swapped)
      (paperStreetCurveCoarseScaleDot r i j swapped true/τ)
      (paperStreetCurveCoarseScaleDot r i j swapped false/τ)
      (paperStreetScalarIsXDot swapped k.2.2)
  let b := fun k : ReserveScalarIndexDot n=>paperStreetBlockForwardDot flip k.2.1
  let a := fun k : ReserveScalarIndexDot n=>paperStreetNormalizedLetterRatioDot r i j swapped k
  let F := fun x=>intrinsicActualOrderedWordDot
    (fun k=>intrinsicContractedSignedCurveDot (Z k) (b k) (a k))
    (paperStreetScalarInnerWordDot n swapped) (paperStreetDilatedScalarCoordinatesDot n τ x)
  let T := (intrinsicBasisAmbientCoordinateDot B q).comp (fderiv ℝ (fun x=>C'.chart (W x)) p)
  let U := intrinsicStreetActualPhysicalWordColumnsDot C' P B q Z b a swapped τ p
  have hFW (x : Fin n→GeneralStreetBlockParamDot) : F x=W x :=
    intrinsicStreetActualNormalizedInnerWord_eq_dot X Y swapped hr hτ i j flip x
  apply ContinuousLinearMap.ext
  intro v
  have hInc := intrinsicStreetActualPhysicalWord_rightIncrement_dot C' P B q hq Z b a swapped τ p v hZ hLoc
  change HasDerivAt (fun t : ℝ=>C'.chart (F (p+t•v)*(F p)⁻¹))
    (intrinsicBasisAmbientEmbeddingDot P B (U v)) 0 at hInc
  have hEq : (fun t : ℝ=>C'.chart (F (p+t•v)*(F p)⁻¹))=
      fun t : ℝ=>C'.chart (W (p+t•v)) := by
    funext t
    change W p = 1 at hW
    rw [hFW,hFW,hW,inv_one,mul_one]
  rw [hEq] at hInc
  have hLine : HasDerivAt (fun t : ℝ=>p+t•v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p
  have hD := hAna.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hLine (by simp)
  have hF : fderiv ℝ (fun x=>C'.chart (W x)) p v=
      intrinsicBasisAmbientEmbeddingDot P B (U v) := hD.deriv.symm.trans hInc.deriv
  change intrinsicBasisAmbientCoordinateDot B q
      (fderiv ℝ (fun x=>C'.chart (W x)) p v)=U v
  rw [hF,intrinsicBasisCoordinate_embedding_dot P B q hq]

/-- Fix a real base radius before choosing the numerical mesh,
even though the existing positive reserve count is written with
a mesh argument. Its proved exact mesh independence gives one
chart analytic collar for every later positive choice of h,τ.
No assumption on the rank or frame enters this collar. -/
theorem intrinsicRankPhysicalWord_analytic_common_before_mesh_dot {m N : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    ∃ r₀ : ℝ,0<r₀ ∧ ∀ h τ : ℝ,
      let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
      ∀ (swapped : Bool) (r : ℝ),0<r → r ≤ r₀→∀ (i j : MaskIndex) (flip : Bool)
        (p : Fin n→GeneralStreetBlockParamDot),‖p‖≤3 →
        AnalyticAt ℝ (fun x=>(intrinsicTwoCenterProductChartDot C).chart
          (intrinsicRankPhysicalWordDot X Y swapped r i j flip x)) p := by
  let n₀ := sampledCommonReserveCountDot (d:=m) (N:=N) 0
  obtain ⟨r₀,hr₀,hA⟩ := intrinsicRankPhysicalWord_uniform_analytic_dot (n:=n₀) C X Y hX hY
  refine ⟨r₀,hr₀,?_⟩
  intro h τ
  have he : sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)=n₀ :=
    intrinsicSampledCommonReserveCount_mesh_independent_dot (h/τ) 0
  rw [he]
  exact hA

/-- The actual literal full physical canonical normalized
right-column matrix has uniformly positive Gram on the true
sample points. This connector takes the already PROVED uniform
pure sample rank and genuine pure loop tangents, and the true
signed half local fields and coefficient series. Its whole-word
chart analyticity is constructed from the fixed analytic group
curves here, before the numerical mesh. The uniform full-entry
bound is the pre-rank coefficient BOX theorem. Neither a full
physical matrix rank nor an assumed physical-word differentiability
or full-entry bound occurs among the inputs.

The input sampled rank+tangents are precisely the conclusions of
intrinsicActualHalfAndPure_uniformSampledRank_dot. The signed
local and series inputs use the SAME held frames. No matrix
group representation, scalar operator estimate or new rank premise. -/
theorem intrinsicRankPhysicalCanonicalGram_of_actualFieldReceipts_dot {m N : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    ∃ r₀ : ℝ,0<r₀ ∧ ∀ (τ h c R D K : ℝ),
      0<τ→0<h→h*((N+1:ℕ):ℝ)≤τ→0<c→4*τ<R→0≤D→1≤K→2*R≤K⁻¹→
      ∀ {Q : Type*} (swapped : Q→Bool) (r : Q→ℝ) (i j : Q→MaskIndex) (flip : Q→Bool)
        (P : Q→Submodule ℝ (E×(ℝ×ℝ))) (B : ∀ p : Q,Module.Basis (Fin m) ℝ (P p))
        (q : ∀ p : Q,(E×(ℝ×ℝ))→ₗ[ℝ]P p),
        (∀ p (z : P p),q p (z:E×(ℝ×ℝ))=z) →
        (∀ p,0<r p ∧ r p≤r₀) →
        let C' := intrinsicTwoCenterProductChartDot C
        let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
        let δ := fun p : Q=>sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot (swapped p) true) (r p) (i p) (j p)
        let η := fun p : Q=>sampledCoarseAxisScaleDot (sampledPhysicalOrderAxisDot (swapped p) false) (r p) (i p) (j p)
        let Zp := fun p : Q=>intrinsicSelectedPureCurveDot (intrinsicStreetAugmentedFirstCurveDot X (swapped p))
          (intrinsicStreetAugmentedHalfCurveDot Y (swapped p)) (δ p/τ) (η p/τ)
        let A := fun p : Q=>actualAxisSampleArrayDot (N:=N)
          (fun axis=>intrinsicActualBasisInverseAdjointDot C' (P p) (B p) (q p) (Zp p axis))
          (fun axis=>intrinsicActualBasisRadialBodyDot C' (B p) (q p) (Zp p axis)) h
        let Z := fun (p : Q) (k : ReserveScalarIndexDot n)=>
          intrinsicSelectedHalfCurveDot (intrinsicStreetAugmentedFirstCurveDot X (swapped p))
            (intrinsicStreetAugmentedHalfCurveDot Y (swapped p))
            (paperStreetCurveCoarseScaleDot (r p) (i p) (j p) (swapped p) true/τ)
            (paperStreetCurveCoarseScaleDot (r p) (i p) (j p) (swapped p) false/τ)
            (paperStreetScalarIsXDot (swapped p) k.2.2)
        let b := fun (p : Q) (k : ReserveScalarIndexDot n)=>paperStreetBlockForwardDot (flip p) k.2.1
        let a := fun (p : Q) (k : ReserveScalarIndexDot n)=>paperStreetNormalizedLetterRatioDot (r p) (i p) (j p) (swapped p) k
        let W := fun p : Q=>intrinsicRankPhysicalWordDot (n:=n) X Y (swapped p) (r p) (i p) (j p) (flip p)
        let p₀ := fun p : Q=>sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) (swapped p)
          (h/τ) (r p) (i p) (j p) (flip p) 0
        let M := fun p : Q=>intrinsicStreetActualPhysicalWordMatrixDot C' (P p) (B p) (q p)
          (Z p) (b p) (a p) (swapped p) τ (p₀ p)
        (∀ (p : Q) (k : PureAxisColumnDot m N),
          HasDerivAt (fun u : ℝ=>intrinsicBasisAmbientCoordinateDot (B p) (q p)
            (C'.chart (intrinsicSampledTwoAxisColumnLoopDot (Zp p) h k u)))
            (sampledOrbitColumnDot (A p) k) 0) →
        (∀ p,c≤sampledOrbitGramDetDot (A p)) →
        (∀ p k,Continuous (Z p k)) →
        (∀ p k,IntrinsicActualLocalCurvePointDot C' (P p) (Z p k)
          (a p k*(paperStreetDilatedScalarCoordinatesDot n τ (p₀ p) k))) →
        (∀ p k t,‖ordinaryTaylorCoeffDot (intrinsicContractedAdjointFieldDot C' (P p) (B p) (q p)
              (Z p k) (b p k) (a p k)) t‖≤D*K^t ∧
            ‖ordinaryTaylorCoeffDot (intrinsicContractedRightFieldDot C' (P p) (B p) (q p)
              (Z p k) (b p k) (a p k)) t‖≤D*K^t) →
        (∀ p k t,t∈Ioo (-R) R →
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
            (intrinsicContractedAdjointFieldDot C' (P p) (B p) (q p)
              (Z p k) (b p k) (a p k)))).sum t=
              intrinsicContractedAdjointFieldDot C' (P p) (B p) (q p) (Z p k) (b p k) (a p k) t ∧
          (paperScalarCoefficientFormalSeriesDot (ordinaryTaylorCoeffDot
            (intrinsicContractedRightFieldDot C' (P p) (B p) (q p)
              (Z p k) (b p k) (a p k)))).sum t=
              intrinsicContractedRightFieldDot C' (P p) (B p) (q p) (Z p k) (b p k) (a p k) t) →
        ∃ c' : ℝ,0<c' ∧ ∀ p,W p (p₀ p)=1 ∧ ‖p₀ p‖≤1 ∧ c'≤(M p*(M p)ᴴ).det := by
  obtain ⟨r₀,hr₀,hAna⟩ := intrinsicRankPhysicalWord_analytic_common_before_mesh_dot (m:=m) (N:=N) C X Y hX hY
  refine ⟨r₀,hr₀,?_⟩
  intro τ h c R D K hτ hh hhτ hc hR hD hK hRK Q swapped r i j flip P B q hq hr
  dsimp only
  intro hTang hRank hZ hLocal hGeom hSeries
  let C' := intrinsicTwoCenterProductChartDot C
  let n := sampledCommonReserveCountDot (d:=m) (N:=N) (h/τ)
  let Z := fun (p : Q) (k : ReserveScalarIndexDot n)=>
    intrinsicSelectedHalfCurveDot (intrinsicStreetAugmentedFirstCurveDot X (swapped p))
      (intrinsicStreetAugmentedHalfCurveDot Y (swapped p))
      (paperStreetCurveCoarseScaleDot (r p) (i p) (j p) (swapped p) true/τ)
      (paperStreetCurveCoarseScaleDot (r p) (i p) (j p) (swapped p) false/τ)
      (paperStreetScalarIsXDot (swapped p) k.2.2)
  let b := fun (p : Q) (k : ReserveScalarIndexDot n)=>paperStreetBlockForwardDot (flip p) k.2.1
  let a := fun (p : Q) (k : ReserveScalarIndexDot n)=>paperStreetNormalizedLetterRatioDot (r p) (i p) (j p) (swapped p) k
  let W := fun p : Q=>intrinsicRankPhysicalWordDot (n:=n) X Y (swapped p) (r p) (i p) (j p) (flip p)
  let p₀ := fun p : Q=>sampledOrderedCommonReserveParamsDot (d:=m) (N:=N) (swapped p)
    (h/τ) (r p) (i p) (j p) (flip p) 0
  let T := fun p : Q=>(intrinsicBasisAmbientCoordinateDot (B p) (q p)).comp
    (fderiv ℝ (fun x=>C'.chart (W p x)) (p₀ p))
  let M := fun p : Q=>intrinsicStreetActualPhysicalWordMatrixDot C' (P p) (B p) (q p)
    (Z p) (b p) (a p) (swapped p) τ (p₀ p)
  have hMesh : (h/τ)*((N+1:ℕ):ℝ)≤1 := by
    calc
      _=(h*((N+1:ℕ):ℝ))/τ := by ring
      _≤τ/τ := div_le_div_of_nonneg_right hhτ hτ.le
      _=1 := div_self hτ.ne'
  have hP₀ (p : Q) : ‖p₀ p‖≤1 :=
    (sampled_ordered_common_reserve_base_norm_dot (d:=m) (N:=N) (swapped p)
      (h/τ) (r p) (i p) (j p) (flip p) (div_nonneg hh.le hτ.le)).trans hMesh
  have hBall (p : Q) : p₀ p∈closedBall (0:Fin n→GeneralStreetBlockParamDot) 3 := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hP₀ p).trans (by norm_num)
  have hA (p : Q) : AnalyticAt ℝ (fun x=>C'.chart (W p x)) (p₀ p) :=
    hAna h τ (swapped p) (r p) (hr p).1 (hr p).2 (i p) (j p) (flip p) (p₀ p)
      ((hP₀ p).trans (by norm_num))
  have hOne (p : Q) : W p (p₀ p)=1 :=
    (intrinsicStreetOrderedPositiveReserve_tau_sample_dot (d:=m) (N:=N) X Y hX.identity hY.identity
      (swapped p) (r p) (i p) (j p) (flip p) h hτ).1
  have hEq (p : Q) :
      T p=intrinsicStreetActualPhysicalWordColumnsDot C' (P p) (B p) (q p)
        (Z p) (b p) (a p) (swapped p) τ (p₀ p) :=
    intrinsicRankPhysicalWord_derivative_at_identity_dot C X Y (swapped p) (hr p).1 hτ
      (i p) (j p) (flip p) (P p) (B p) (q p) (hq p) (p₀ p) (hOne p) (hA p) (hZ p) (hLocal p)
  obtain ⟨M₀,hM₀,hBound₀⟩ := intrinsicStreetActualPhysicalWordMatrix_entry_box_dot (m:=m) (N:=n)
    C' false τ R D K hτ hR hD hK hRK
  obtain ⟨M₁,hM₁,hBound₁⟩ := intrinsicStreetActualPhysicalWordMatrix_entry_box_dot (m:=m) (N:=n)
    C' true τ R D K hτ hR hD hK hRK
  have hBound (p : Q) (j : Fin m) (k : ReserveScalarIndexDot n) : |M p j k|≤max M₀ M₁ := by
    cases hswap : swapped p
    · have he : |M p j k|≤M₀ := by
        simpa only [M,hswap] using hBound₀ (P p) (B p) (q p) (Z p) (b p) (a p)
          (hGeom p) (hSeries p) (p₀ p) (hBall p) j k
      exact he.trans (le_max_left _ _)
    · have he : |M p j k|≤M₁ := by
        simpa only [M,hswap] using hBound₁ (P p) (B p) (q p) (Z p) (b p) (a p)
          (hGeom p) (hSeries p) (p₀ p) (hBall p) j k
      exact he.trans (le_max_right _ _)
  have hBound' (p : Q) (j : Fin m) (k : ReserveScalarIndexDot n) :
      |T p (canonicalReserveDirectionDot n k) j|≤max M₀ M₁ := by
    rw [hEq p]
    exact hBound p j k
  obtain ⟨r₁,hr₁,hRank'⟩ := intrinsicRankPhysicalCanonicalGram_uniform_dot (m:=m) (N:=N)
    C X Y hX.identity hY.identity swapped r i j flip P B q τ h c (max M₀ M₁)
    hτ hh hhτ hc (hM₀.trans (le_max_left _ _)) hA hTang hRank hBound'
  refine ⟨r₁,hr₁,?_⟩
  intro p
  obtain ⟨hW,hP,hG⟩ := hRank' p
  have hMatrix : (Matrix.of (fun j k=>T p (canonicalReserveDirectionDot n k) j) :
      Matrix (Fin m) (ReserveScalarIndexDot n) ℝ)=M p := by
    ext j k
    change T p (canonicalReserveDirectionDot n k) j=_
    rw [hEq p]
    rfl
  refine ⟨hW,hP,?_⟩
  change r₁ ≤ ((M p)*(M p)ᴴ).det
  rw [← hMatrix]
  exact hG

#print axioms intrinsicRankPhysicalWord_derivative_at_identity_dot
#print axioms intrinsicRankPhysicalWord_analytic_common_before_mesh_dot
#print axioms intrinsicRankPhysicalCanonicalGram_of_actualFieldReceipts_dot

end Wigner.Supplement51.Parametric
