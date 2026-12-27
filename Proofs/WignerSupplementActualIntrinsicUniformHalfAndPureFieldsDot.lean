module
public import WignerSupplementActualIntrinsicUniformSeriesDerivativesDot

@[expose] public section

/-! All actual intrinsic normalized half and pure fields in a
SINGLE already selected admissible maximum frame, with true
uniform local curve data and common analytic coefficient and
derivative bounds. The original chart radius and actual
underlying curve data are chosen BEFORE independent scales and
frame parameters. No finite-word determinant, rank or scalar
estimate is presumed. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open Set Filter Metric
open scoped Topology ContDiff BigOperators

structure IntrinsicUniformAnalyticFieldDot {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : P→ℝ→E) (r : ℝ) : Prop where
  analytic : ∀ p t,t∈Ioo (-r) r → AnalyticAt ℝ (f p) t
  geometric : paperUniformTaylorGeomBoundDot f
  series : ∀ p t,t∈Ioo (-r) r →
    HasSum (fun n=>t^n • ordinaryTaylorCoeffDot (f p) n) (f p t)
  jets : paperUniformDerivativeBoundDot f (Ioo (-r) r)

theorem intrinsicUniformAnalyticField_of_geom_dot {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : P→ℝ→E) (T : ℝ) (hT : 0<T)
    (hf : ∀ p t,t∈Ioo (-T) T → AnalyticAt ℝ (f p) t)
    (hGeom : paperUniformTaylorGeomBoundDot f) :
    ∃ r : ℝ,0<r ∧ r≤T ∧ IntrinsicUniformAnalyticFieldDot f r := by
  obtain ⟨A,K,r,hA,hK,hr,hrT,_,hcoef,hSeries,hJets⟩ :=
    intrinsicUniformActualGeom_derivative_dot f T hT hf hGeom
  have hRT : r≤T := by linarith
  refine ⟨r,hr,hRT,?_⟩
  exact ⟨fun p t ht=>hf p t ⟨by linarith [ht.1],ht.2.trans_le hRT⟩,
    ⟨A,K,hA,hK,hcoef⟩,
    fun p t ht=>hSeries p t ((abs_lt.mpr ht).trans (by linarith)),hJets⟩

theorem IntrinsicUniformAnalyticFieldDot.restrict_dot {P E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : P→ℝ→E} {r r' : ℝ}
    (h : IntrinsicUniformAnalyticFieldDot f r) (hr : r'≤r) :
    IntrinsicUniformAnalyticFieldDot f r' := by
  have hs : Ioo (-r') r'⊆Ioo (-r) r :=
    fun t ht=>⟨by linarith [ht.1],ht.2.trans_le hr⟩
  refine ⟨fun p t ht=>h.analytic p t (hs ht),h.geometric,
    fun p t ht=>h.series p t (hs ht),?_⟩
  intro n
  obtain ⟨M,hM,hB⟩ := h.jets n
  exact ⟨M,hM,fun p t ht=>hB p t (hs ht)⟩

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

structure IntrinsicActualLocalCurvePointDot (P : Submodule ℝ E) (Z : ℝ→G) (t : ℝ) : Prop where
  left : intrinsicCurveLeftBodyDot C Z t∈P
  inverse : ∀ v : E,v∈P → intrinsicCurveInverseAdjointDot C Z t v∈P
  forward : ∀ v : E,v∈P → intrinsicCurveForwardAdjointDot C Z t v∈P
  conj : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (Z t)) 0
  conjInv : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (Z t)⁻¹) 0
  leftIncrement : HasDerivAt (fun s : ℝ=>C.chart ((Z t)⁻¹*Z (t+s)))
    (intrinsicCurveLeftBodyDot C Z t) 0

/-- Uniform actual local membership, conjugation differentiability
and true scaled left-increment derivative before the scale
parameter is chosen. -/
theorem intrinsicActualScaledCurve_local_common_dot (P : Submodule ℝ E) (Z : ℝ→G)
    (hZ : IntrinsicGeneratedCurveDataDot C P Z) :
    ∃ r : ℝ,0<r ∧ ∀ s : ℝ,|s|≤1 → ∀ t : ℝ,t∈Ioo (-r) r →
      IntrinsicActualLocalCurvePointDot C P (fun u=>Z (s*u)) t := by
  have hNear := hZ.left.and (hZ.inverse.and (hZ.forward.and
    ((intrinsicCurve_conjugation_near_dot C Z hZ.actual).and
      (intrinsicCurve_increment_analytic_near_dot C Z hZ.actual))))
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨r,hr,?_⟩
  intro s hs t ht
  have hst : s*t∈Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg t)).trans_lt
      (by simpa only [one_mul] using abs_lt.mpr ht)
  have hAt := hR hst
  have hd := oneParamActualScaledLine_leftIncrement_hasDerivAt_dot C (fun _ : ℝ=>Z)
    0 s t hAt.2.2.2.2
  have he : intrinsicCurveLeftBodyDot C (fun u=>Z (s*u)) t=
      s • intrinsicCurveLeftBodyDot C Z (s*t) := by
    rw [intrinsicCurveLeftBody_actual_dot]
    exact hd.deriv
  refine ⟨?_,hAt.2.1,hAt.2.2.1,hAt.2.2.2.1.1,hAt.2.2.2.1.2,?_⟩
  · rw [he]
    exact P.smul_mem s hAt.1
  · rw [he]
    exact hd

/-- From true normalized radial recurrence and true inverse
product, the actual inverse and forward adjoint coefficient
families both have a uniform geometric bound. No estimate on
the ambient coordinate inverse occurs. -/
theorem intrinsicActualBasisAdjoints_uniform_geometric_dot {m : ℕ} {Q : Type*} :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    ∀ (P : LieSubalgebra ℝ E) (b : Q→Module.Basis (Fin m) ℝ P) (q : E→ₗ[ℝ]P),
      (∀ z : P,q (z:E)=z)→∀ Z : Q→ℝ→G,
      (∀ p,IntrinsicGeneratedCurveDataDot C P.toSubmodule (Z p))→
      ∀ B : ℝ,0≤B→(∀ p i j l,|(b p).equivFun ⁅b p i,b p j⁆ l|≤B)→
      paperUniformTaylorGeomBoundDot (fun p=>intrinsicActualBasisRadialBodyDot C (b p) q (Z p))→
      paperUniformTaylorGeomBoundDot
        (fun p=>intrinsicActualBasisInverseAdjointDot C P.toSubmodule (b p) q (Z p)) ∧
      paperUniformTaylorGeomBoundDot
        (fun p=>intrinsicActualBasisForwardAdjointDot C P.toSubmodule (b p) q (Z p)) := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  intro P b q hq Z hZ B hB hbr hRad
  obtain ⟨M,K,hM,hK,hGeom⟩ := hRad
  let J := fun p=>paperNormalizedBracketCLMDot (paperBasisAdOperatorDot (b p))
  let L := fun p=>intrinsicActualBasisRadialBodyDot C (b p) q (Z p)
  let A := fun p=>intrinsicActualBasisInverseAdjointDot C P.toSubmodule (b p) q (Z p)
  let F := fun p=>intrinsicActualBasisForwardAdjointDot C P.toSubmodule (b p) q (Z p)
  have hKop (p : Q) (i : Fin m) : ‖paperBasisAdOperatorDot (b p) i‖≤(m:ℝ)*B := by
    simpa only [Fintype.card_fin] using paperBasisAdOperator_norm_le_dot (b p) B hB (hbr p) i
  have hJ (p : Q) : ‖J p‖≤m*(m*B) :=
    paperNormalizedBracketCLM_norm_le_dot (paperBasisAdOperatorDot (b p)) (m*B) (by positivity)
      (hKop p)
  have hAGeom : paperUniformTaylorGeomBoundDot A :=
    paperAdjointCoeff_geometric_of_actualRecurrence_dot J L A (m*(m*B)) M K
      (by positivity) hM hK hJ hGeom
      (fun p=>intrinsicActualBasisRadialFormalAdjoint_dot C P (b p) q hq (Z p) (hZ p))
  have hA : ∀ p,AnalyticAt ℝ (A p) 0 :=
    fun p=>(intrinsicActualBasisAdjoints_analytic_dot C P.toSubmodule (b p) q (Z p) (hZ p).actual).1
  have hA₀ : ∀ p,A p 0=1 :=
    fun p=>intrinsicActualBasisInverseAdjoint_zero_dot C P.toSubmodule (b p) q hq (Z p) (hZ p).actual
  obtain ⟨C₁,K₁,hC₁,hK₁,hBGeom⟩ :=
    paperActualInverse_uniform_geometric_dot A hA hA₀ ContinuousLinearMap.norm_id_le hAGeom
  refine ⟨hAGeom,C₁,K₁,hC₁,hK₁,?_⟩
  intro p n
  have he : (fun t=>Ring.inverse (A p t)) =ᶠ[𝓝 (0:ℝ)] F p := by
    filter_upwards [intrinsicActualBasisAdjoints_inverse_near_dot C P.toSubmodule (b p) q hq
      (Z p) (hZ p)] with t ht
    let u : (((Fin m→ℝ)→L[ℝ](Fin m→ℝ)))ˣ := ⟨A p t,F p t,ht.1,ht.2⟩
    exact Ring.inverse_unit u
  rw [←ordinaryTaylorCoeff_congr_dot he n]
  exact hBGeom p n

/-- Both physical uses of an actual field are selected explicitly:
half=true uses X or Y; half=false uses X or the literal square
Y². Axis=true is always the first original curve, independently
of the physical mask order. -/
def intrinsicSelectedHalfOrPureCurveDot (X Y : ℝ→G) (δ η : ℝ) (half axis : Bool) : ℝ→G :=
  if half then intrinsicSelectedHalfCurveDot X Y δ η axis
  else intrinsicSelectedPureCurveDot X Y δ η axis

/-- Actual shared uniform field family for the literal half and
pure curves and the same chosen finite maximum basis. The
actual interval, coefficients, jets and local group derivatives
come from true original analytic curves. The formal recurrence
is exposed only after the actual normalized ODE. -/
theorem intrinsicActualHalfAndPure_uniformFields_dot {m : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    letI : LieRing E := intrinsicChartLieRingDot C
    letI : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
    let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
    let U := fun k=>W k 0
    let V := fun k=>W 0 k
    let P := paperGeneratedPureLieDot U V
    ∀ q : E→ₗ[ℝ]P,(∀ z : P,q (z:E)=z)→
      ∀ b : Module.Basis (Fin m) ℝ P,∀ S : Finset PureBigradedBracketWordDot,
        let v := fun k : S=>paperGeneratedPureWordDot U V k
        let deg := fun k : S=>pureWordDegreeDot k
        (∀ i j,weightedDownspanDot ℝ (paperGeneratedPureWordDot U V) pureWordDegreeDot i j =
          weightedDownspanDot ℝ v deg i j) →
        gradedUniformFrameTailBoundDot b v deg →
        ∀ ρ B : ℝ,ρ≤1→0≤B →
        let Fam := PaperAdmissibleScaledFrameDot b v deg ρ B×Bool×Bool
        let bP := fun p : Fam=>paperAdmissibleFrameBasisDot b v deg p.1
        let Z := fun p : Fam=>intrinsicSelectedHalfOrPureCurveDot X Y p.1.δ p.1.η p.2.1 p.2.2
        let Left := fun p=>intrinsicActualBasisLeftBodyDot C (bP p) q (Z p)
        let Rad := fun p=>intrinsicActualBasisRadialBodyDot C (bP p) q (Z p)
        let Inv := fun p=>intrinsicActualBasisInverseAdjointDot C P.toSubmodule (bP p) q (Z p)
        let Fwd := fun p=>intrinsicActualBasisForwardAdjointDot C P.toSubmodule (bP p) q (Z p)
        ∃ r : ℝ,0<r ∧
          (∀ p,IntrinsicGeneratedCurveDataDot C P.toSubmodule (Z p)) ∧
          (∀ p t,t∈Ioo (-r) r→IntrinsicActualLocalCurvePointDot C P.toSubmodule (Z p) t) ∧
          IntrinsicUniformAnalyticFieldDot Left r ∧ IntrinsicUniformAnalyticFieldDot Rad r ∧
          IntrinsicUniformAnalyticFieldDot Inv r ∧ IntrinsicUniformAnalyticFieldDot Fwd r ∧
          ∀ p,FormalRadialAdjointDot
            (forgetContinuousBracketDot (paperNormalizedBracketCLMDot (paperBasisAdOperatorDot (bP p))))
            (ordinaryTaylorCoeffDot (Rad p))
            (fun n=>(ordinaryTaylorCoeffDot (Inv p) n).toLinearMap) := by
  let : LieRing E := intrinsicChartLieRingDot C
  let : LieAlgebra ℝ E := intrinsicChartLieAlgebraDot C
  dsimp only
  intro q hq b S hdown hTail ρ B hρ hB
  let W := ordinaryBivariateTaylorCoeffDot (intrinsicActualSymmetricRadialBodyDot C X Y)
  let U := fun k=>W k 0
  let V := fun k=>W 0 k
  let P := paperGeneratedPureLieDot U V
  let v := fun k : S=>paperGeneratedPureWordDot U V k
  let deg := fun k : S=>pureWordDegreeDot k
  let Fam := PaperAdmissibleScaledFrameDot b v deg ρ B×Bool×Bool
  let bP := fun p : Fam=>paperAdmissibleFrameBasisDot b v deg p.1
  let Z := fun p : Fam=>intrinsicSelectedHalfOrPureCurveDot X Y p.1.δ p.1.η p.2.1 p.2.2
  let Left := fun p=>intrinsicActualBasisLeftBodyDot C (bP p) q (Z p)
  let Rad := fun p=>intrinsicActualBasisRadialBodyDot C (bP p) q (Z p)
  let Inv := fun p=>intrinsicActualBasisInverseAdjointDot C P.toSubmodule (bP p) q (Z p)
  let Fwd := fun p=>intrinsicActualBasisForwardAdjointDot C P.toSubmodule (bP p) q (Z p)
  have hData := intrinsicActualHalfAndPure_generatedData_dot C X Y hX hY
  let YY := fun t=>Y t*Y t
  have hdx : IntrinsicGeneratedCurveDataDot C P.toSubmodule X := hData.1
  have hdy : IntrinsicGeneratedCurveDataDot C P.toSubmodule Y := hData.2.1
  have hdz : IntrinsicGeneratedCurveDataDot C P.toSubmodule YY := hData.2.2
  have hZdata (p : Fam) : IntrinsicGeneratedCurveDataDot C P.toSubmodule (Z p) := by
    rcases p with ⟨F,k,a⟩
    cases k <;> cases a
    · exact intrinsicGeneratedCurveData_scale_dot C P.toSubmodule YY hdz F.η
    · exact intrinsicGeneratedCurveData_scale_dot C P.toSubmodule X hdx F.δ
    · exact intrinsicGeneratedCurveData_scale_dot C P.toSubmodule Y hdy F.η
    · exact intrinsicGeneratedCurveData_scale_dot C P.toSubmodule X hdx F.δ
  obtain ⟨rX,hrX,hAnaX⟩ := intrinsicActualScaledCurve_analytic_common_dot C X hX
  obtain ⟨rY,hrY,hAnaY⟩ := intrinsicActualScaledCurve_analytic_common_dot C Y hY
  obtain ⟨rZ,hrZ,hAnaZ⟩ := intrinsicActualScaledCurve_analytic_common_dot C YY hdz.actual
  obtain ⟨uX,huX,hLocalX⟩ := intrinsicActualScaledCurve_local_common_dot C P.toSubmodule X hdx
  obtain ⟨uY,huY,hLocalY⟩ := intrinsicActualScaledCurve_local_common_dot C P.toSubmodule Y hdy
  obtain ⟨uZ,huZ,hLocalZ⟩ := intrinsicActualScaledCurve_local_common_dot C P.toSubmodule YY hdz
  let T := min (min rX (min rY rZ)) (min uX (min uY uZ))
  have hT : 0<T := lt_min (lt_min hrX (lt_min hrY hrZ)) (lt_min huX (lt_min huY huZ))
  have hTrX : T≤rX := (min_le_left _ _).trans (min_le_left _ _)
  have hTrY : T≤rY := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTrZ : T≤rZ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hTuX : T≤uX := (min_le_right _ _).trans (min_le_left _ _)
  have hTuY : T≤uY := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTuZ : T≤uZ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hI (r : ℝ) (hr : T≤r) : Ioo (-T) T⊆Ioo (-r) r :=
    fun t ht=>⟨by linarith [ht.1],ht.2.trans_le hr⟩
  have hδ (F : PaperAdmissibleScaledFrameDot b v deg ρ B) : |F.δ|≤1 := by
    rw [abs_of_pos F.hδ]
    exact F.hdρ.trans hρ
  have hη (F : PaperAdmissibleScaledFrameDot b v deg ρ B) : |F.η|≤1 := by
    rw [abs_of_pos F.hη]
    exact F.heρ.trans hρ
  have hLocal (p : Fam) (t : ℝ) (ht : t∈Ioo (-T) T) :
      IntrinsicActualLocalCurvePointDot C P.toSubmodule (Z p) t := by
    rcases p with ⟨F,k,a⟩
    cases k <;> cases a
    · exact hLocalZ F.η (hη F) t (hI uZ hTuZ ht)
    · exact hLocalX F.δ (hδ F) t (hI uX hTuX ht)
    · exact hLocalY F.η (hη F) t (hI uY hTuY ht)
    · exact hLocalX F.δ (hδ F) t (hI uX hTuX ht)
  have hAna (p : Fam) (t : ℝ) (ht : t∈Ioo (-T) T) :
      AnalyticAt ℝ (intrinsicCurveLeftBodyDot C (Z p)) t ∧
      AnalyticAt ℝ (intrinsicCurveRadialBodyDot C (Z p)) t ∧
      AnalyticAt ℝ (intrinsicCurveInverseAdjointDot C (Z p)) t ∧
      AnalyticAt ℝ (intrinsicCurveForwardAdjointDot C (Z p)) t := by
    rcases p with ⟨F,k,a⟩
    cases k <;> cases a
    · exact hAnaZ F.η (hη F) t (hI rZ hTrZ ht)
    · exact hAnaX F.δ (hδ F) t (hI rX hTrX ht)
    · exact hAnaY F.η (hη F) t (hI rY hTrY ht)
    · exact hAnaX F.δ (hδ F) t (hI rX hTrX ht)
  have hLeftAna (p : Fam) (t : ℝ) (ht : t∈Ioo (-T) T) : AnalyticAt ℝ (Left p) t :=
    ((intrinsicBasisAmbientCoordinateDot (bP p) q).analyticAt
      (intrinsicCurveLeftBodyDot C (Z p) t)).comp (hAna p t ht).1
  have hRadAna (p : Fam) (t : ℝ) (ht : t∈Ioo (-T) T) : AnalyticAt ℝ (Rad p) t :=
    ((intrinsicBasisAmbientCoordinateDot (bP p) q).analyticAt
      (intrinsicCurveRadialBodyDot C (Z p) t)).comp (hAna p t ht).2.1
  have hInvAna (p : Fam) (t : ℝ) (ht : t∈Ioo (-T) T) : AnalyticAt ℝ (Inv p) t :=
    ((intrinsicBasisAdjointTransportCLMDot P.toSubmodule (bP p) q).analyticAt
      (intrinsicCurveInverseAdjointDot C (Z p) t)).comp (hAna p t ht).2.2.1
  have hFwdAna (p : Fam) (t : ℝ) (ht : t∈Ioo (-T) T) : AnalyticAt ℝ (Fwd p) t :=
    ((intrinsicBasisAdjointTransportCLMDot P.toSubmodule (bP p) q).analyticAt
      (intrinsicCurveForwardAdjointDot C (Z p) t)).comp (hAna p t ht).2.2.2
  obtain ⟨M,K,hM,hK,hLeft⟩ :=
    intrinsicActualBasisLeftBodies_uniform_geometric_dot C X Y hX hY q hq b S hdown hTail ρ B hρ
  have hLeftGeom : paperUniformTaylorGeomBoundDot Left := by
    refine ⟨M,K,hM,hK,?_⟩
    intro p n
    rcases p with ⟨F,k,a⟩
    cases k <;> cases a
    · exact (hLeft F n).2.2
    · exact (hLeft F n).1
    · exact (hLeft F n).2.1
    · exact (hLeft F n).1
  have hRadGeom : paperUniformTaylorGeomBoundDot Rad :=
    intrinsicActualRadialGeom_of_left_dot C P bP q Z (fun p=>(hZdata p).actual) hLeftGeom
  have hbr (p : Fam) (i j l : Fin m) : |(bP p).equivFun ⁅bP p i,bP p j⁆ l|≤B := by
    simpa only [bP,paperAdmissibleFrameBasisDot,paperFrameBasis_equivFun_dot,
      paperFrameBasis_apply_dot] using p.1.bracketBound i j l
  obtain ⟨hInvGeom,hFwdGeom⟩ := intrinsicActualBasisAdjoints_uniform_geometric_dot C
    P bP q hq Z hZdata B hB hbr hRadGeom
  obtain ⟨rL,hrL,hrLT,hL⟩ := intrinsicUniformAnalyticField_of_geom_dot Left T hT hLeftAna hLeftGeom
  obtain ⟨rR,hrR,_hrRT,hR⟩ := intrinsicUniformAnalyticField_of_geom_dot Rad T hT hRadAna hRadGeom
  obtain ⟨rI,hrI,_hrIT,hInv⟩ := intrinsicUniformAnalyticField_of_geom_dot Inv T hT hInvAna hInvGeom
  obtain ⟨rF,hrF,_hrFT,hFwd⟩ := intrinsicUniformAnalyticField_of_geom_dot Fwd T hT hFwdAna hFwdGeom
  let r := min rL (min rR (min rI rF))
  have hr : 0<r := lt_min hrL (lt_min hrR (lt_min hrI hrF))
  have hrL' : r≤rL := min_le_left _ _
  have hrR' : r≤rR := (min_le_right _ _).trans (min_le_left _ _)
  have hrI' : r≤rI := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrF' : r≤rF := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrT : r≤T := hrL'.trans hrLT
  exact ⟨r,hr,hZdata,fun p t ht=>hLocal p t
      ⟨by linarith [ht.1],ht.2.trans_le hrT⟩,
    hL.restrict_dot hrL',hR.restrict_dot hrR',hInv.restrict_dot hrI',hFwd.restrict_dot hrF',
    fun p=>intrinsicActualBasisRadialFormalAdjoint_dot C P (bP p) q hq (Z p) (hZdata p)⟩

#print axioms intrinsicUniformAnalyticField_of_geom_dot
#print axioms IntrinsicUniformAnalyticFieldDot.restrict_dot
#print axioms intrinsicActualScaledCurve_local_common_dot
#print axioms intrinsicActualBasisAdjoints_uniform_geometric_dot
#print axioms intrinsicActualHalfAndPure_uniformFields_dot
end Wigner.Supplement51.Parametric
