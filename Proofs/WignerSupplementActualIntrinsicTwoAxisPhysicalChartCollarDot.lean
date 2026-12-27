module

public import WignerSupplementActualIntrinsicTwoAxisCanonicalSampleFactorDot
public import WignerSupplementActualIntrinsicStreetPhysicalWordDot
public import WignerSupplementActualCompactAnalyticGroupWordEndpointCollarDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Metric Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open WignerPaperISteinStreet Flandrin.Graph
open scoped Topology BigOperators

/-- The true number of literal letters depends on the finite
original sample index and word depth, not on the numerical mesh. -/
theorem intrinsicSampledCommonReserveCount_mesh_independent_dot {d N : ℕ} (h k : ℝ) :
    sampledCommonReserveCountDot (d:=d) (N:=N) h=
      sampledCommonReserveCountDot (d:=d) (N:=N) k := by
  classical
  have hCol (j : PureAxisColumnDot d N) :
      (sampledColumnLiteralLettersDot h j).length=(sampledColumnLiteralLettersDot k j).length := by
    simp [sampledColumnLiteralLettersDot]
  have hList (L : List (PureAxisColumnDot d N)) :
      (L.flatMap (sampledColumnLiteralLettersDot h)).length=
        (L.flatMap (sampledColumnLiteralLettersDot k)).length := by
    induction L with
    | nil=>rfl
    | cons j L ih=>
      simp only [List.flatMap_cons,List.length_append,hCol j,ih]
  unfold sampledCommonReserveCountDot sampledCommonLiteralLettersDot
  rw [hList]

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The signed original augmented half or first curve before
independent physical scalar contractions. It uses the identical
fixed scalar slot, physical coordinate order and original sign
as the actual Street group-word provider. -/
def intrinsicRankOriginalSignedLetterDot {n : ℕ} (X Y : ℝ→G)
    (swapped flip : Bool) (k : ReserveScalarIndexDot n) (t : ℝ) :
    IntrinsicStreetAugmentedGroupDot G :=
  let Z := if paperStreetScalarIsXDot swapped k.2.2 then intrinsicStreetAugmentedFirstCurveDot X swapped
    else intrinsicStreetAugmentedHalfCurveDot Y swapped
  if paperStreetBlockForwardDot flip k.2.1 then Z t else (Z t)⁻¹

/-- Each original signed scalar coordinate is an actual
analytic chart expression through the true group identity. -/
theorem intrinsicRankOriginalSignedLetter_expr_dot {n : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y)
    (swapped flip : Bool) (k : ReserveScalarIndexDot n) :
    OneParamChartAnalyticExprDot (intrinsicTwoCenterProductChartDot C)
      (fun x : ReserveScalarIndexDot n→ℝ=>intrinsicRankOriginalSignedLetterDot X Y swapped flip k (x k)) 0 := by
  let C' := intrinsicTwoCenterProductChartDot C
  let Z := if paperStreetScalarIsXDot swapped k.2.2 then intrinsicStreetAugmentedFirstCurveDot X swapped
    else intrinsicStreetAugmentedHalfCurveDot Y swapped
  have hZ : PaperAnalyticGroupCurveDot C' Z := by
    dsimp [Z]
    split
    · exact intrinsicStreetAugmentedFirstCurve_analytic_dot C X hX swapped
    · exact intrinsicStreetAugmentedHalfCurve_analytic_dot C Y hY swapped
  let L : (ReserveScalarIndexDot n→ℝ)→L[ℝ]ℝ := ContinuousLinearMap.proj k
  have hA : AnalyticAt ℝ (fun t=>C'.chart (Z t)) (L 0) := by
    rw [map_zero]
    exact hZ.analytic
  have hExpr : OneParamChartAnalyticExprDot C' (fun x : ReserveScalarIndexDot n→ℝ=>Z (x k)) 0 :=
    ⟨hZ.identity,(hZ.continuous.comp (continuous_apply k)).continuousAt,
      hA.comp (L.analyticAt 0)⟩
  cases h : paperStreetBlockForwardDot flip k.2.1
  · simpa [intrinsicRankOriginalSignedLetterDot,Z,h] using oneParamChartExpr_inv_dot C' hExpr
  · simpa [intrinsicRankOriginalSignedLetterDot,Z,h] using hExpr

/-- Exact mixed ordered word, including repeated scalar slots,
is analytic through identity. Induction uses the true chart
product at identity, not addition or a matrix substitute. -/
theorem intrinsicRankOriginalSignedWord_expr_dot {n : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y)
    (swapped flip : Bool) (L : List (ReserveScalarIndexDot n)) :
    OneParamChartAnalyticExprDot (intrinsicTwoCenterProductChartDot C)
      (intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y swapped flip) L) 0 := by
  induction L with
  | nil =>
    change OneParamChartAnalyticExprDot (intrinsicTwoCenterProductChartDot C)
      (fun _ : ReserveScalarIndexDot n→ℝ=>(1:IntrinsicStreetAugmentedGroupDot G)) 0
    exact ⟨rfl,continuousAt_const,analyticAt_const⟩
  | cons k L ih =>
    change OneParamChartAnalyticExprDot (intrinsicTwoCenterProductChartDot C)
      (fun x=>intrinsicRankOriginalSignedLetterDot X Y swapped flip k (x k)*
        intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y swapped flip) L x) 0
    exact oneParamChartExpr_mul_dot (intrinsicTwoCenterProductChartDot C)
      (intrinsicRankOriginalSignedLetter_expr_dot C X Y hX hY swapped flip k) ih

/-- One common true analytic collar for the original finite
word, over both physical axis orders and both product signs.
The fixed numerical length n is chosen before this radius.
No derivative of a moving max frame enters this argument. -/
theorem intrinsicRankOriginalSignedInnerWord_common_analytic_dot {n : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    ∃ R : ℝ,0<R ∧ ∀ (swapped flip : Bool) (x : ReserveScalarIndexDot n→ℝ),‖x‖<R →
      AnalyticAt ℝ (fun y=>(intrinsicTwoCenterProductChartDot C).chart
        (intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y swapped flip)
          (paperStreetScalarInnerWordDot n swapped) y)) x := by
  classical
  have h (p : Bool×Bool) : ∀ᶠ x in 𝓝 (0 : ReserveScalarIndexDot n→ℝ),
      AnalyticAt ℝ (fun y=>(intrinsicTwoCenterProductChartDot C).chart
        (intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y p.1 p.2)
          (paperStreetScalarInnerWordDot n p.1) y)) x :=
    (intrinsicRankOriginalSignedWord_expr_dot C X Y hX hY p.1 p.2
      (paperStreetScalarInnerWordDot n p.1)).analytic.eventually_analyticAt
  have hAll : ∀ᶠ x in 𝓝 (0 : ReserveScalarIndexDot n→ℝ),∀ p∈(Finset.univ : Finset (Bool×Bool)),
      AnalyticAt ℝ (fun y=>(intrinsicTwoCenterProductChartDot C).chart
        (intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y p.1 p.2)
          (paperStreetScalarInnerWordDot n p.1) y)) x :=
    (Filter.eventually_all_finset Finset.univ).mpr (fun p _=>h p)
  obtain ⟨R,hR,hBall⟩ := Metric.mem_nhds_iff.mp hAll
  refine ⟨R,hR,?_⟩
  intro swapped flip x hx
  have hx' : x∈Metric.ball (0:ReserveScalarIndexDot n→ℝ) R := by
    simpa only [Metric.mem_ball,dist_zero_right] using hx
  exact hBall hx' (swapped,flip) (Finset.mem_univ _)

/-- Actual linear map from the complete original reserve slots
to the true physical time of every scalar letter. The same
physical coordinate appears twice for the literal Y-half pair
in the word, but it occurs only once in this independent array. -/
def intrinsicRankPhysicalTimeMapDot (n : ℕ) (r : ℝ) (i j : MaskIndex) :
    (Fin n→GeneralStreetBlockParamDot)→L[ℝ](ReserveScalarIndexDot n→ℝ) :=
  ({ toFun := fun p k=>paperStreetLetterPhysicalScaleDot r i j k.2.1 k.2.2*
      reserveScalarCoordinatesDot n p k
     map_add' := by
       intro x y
       funext k
       simp only [map_add,Pi.add_apply,mul_add]
     map_smul' := by
       intro c x
       funext k
       simp [map_smul,Pi.smul_apply,smul_eq_mul,mul_left_comm] } :
    (Fin n→GeneralStreetBlockParamDot)→ₗ[ℝ](ReserveScalarIndexDot n→ℝ)).toContinuousLinearMap

theorem intrinsicRankPhysicalTimeMap_norm_dot {n : ℕ} {r : ℝ} (hr : 0<r) (i j : MaskIndex)
    (p : Fin n→GeneralStreetBlockParamDot) :
    ‖intrinsicRankPhysicalTimeMapDot n r i j p‖≤r*‖p‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hr.le (norm_nonneg _))).mpr
  intro k
  let s := paperStreetLetterPhysicalScaleDot r i j k.2.1 k.2.2
  have hs : 0<s ∧ s≤r := by
    dsimp [s]
    rw [paperStreetLetterPhysicalScale_curve_dot r i j k.2.1 false k.2.2]
    exact paperStreetCurvePhysicalScale_pos_le_dot hr (paperStreetBlockMaskDot i j k.2.1)
      false (paperStreetScalarIsXDot false k.2.2)
  change ‖s*reserveScalarCoordinatesDot n p k‖≤_
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hs.1]
  exact mul_le_mul hs.2 (reserve_scalar_coordinate_abs_dot p k) (abs_nonneg _) hr.le

/-- Literal original group word at actual physical times is
exactly the same true signed scalar word with the physical
linear time map; no variable rank or chart multiplication is
used in this equality. -/
theorem intrinsicRankPhysicalWord_originalTime_eq_dot {n : ℕ} (X Y : ℝ→G)
    (swapped : Bool) (r : ℝ) (i j : MaskIndex) (flip : Bool)
    (p : Fin n→GeneralStreetBlockParamDot) :
    intrinsicRankPhysicalWordDot X Y swapped r i j flip p=
      intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y swapped flip)
        (paperStreetScalarInnerWordDot n swapped) (intrinsicRankPhysicalTimeMapDot n r i j p) := by
  have hLetter (k : ReserveScalarIndexDot n) :
      intrinsicStreetPhysicalGroupLetterDot X Y swapped r i j flip k (reserveScalarCoordinatesDot n p k)=
        intrinsicRankOriginalSignedLetterDot X Y swapped flip k (intrinsicRankPhysicalTimeMapDot n r i j p k) := by
    rfl
  have hWord (L : List (ReserveScalarIndexDot n)) :
      intrinsicActualOrderedWordDot (intrinsicStreetPhysicalGroupLetterDot X Y swapped r i j flip)
        L (reserveScalarCoordinatesDot n p)=
      intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y swapped flip) L
        (intrinsicRankPhysicalTimeMapDot n r i j p) := by
    induction L with
    | nil=>rfl
    | cons k L ih=>
      rw [intrinsicActualOrderedWord_cons_dot,intrinsicActualOrderedWord_cons_dot,hLetter k,ih]
  unfold intrinsicRankPhysicalWordDot
  rw [←intrinsicStreetActualScalarInnerWord_eq_dot X Y swapped r i j flip p]
  exact hWord (paperStreetScalarInnerWordDot n swapped)

/-- The actual complete physical chart word is analytic at
every point of the radius-three parameter cube, after one
fixed physical base-radius choice. This radius depends on
originary analytic curves and fixed word length only, not on
the sampled mesh, dyadic indices, signs or adapted frame.
The extra strict factor 4 is harmless and reserved for the
actual moving-endpoint collar. -/
theorem intrinsicRankPhysicalWord_uniform_analytic_dot {n : ℕ}
    (X Y : ℝ→G) (hX : PaperAnalyticGroupCurveDot C X) (hY : PaperAnalyticGroupCurveDot C Y) :
    ∃ R : ℝ,0<R ∧ ∀ (swapped : Bool) (r : ℝ),0<r → r ≤ R→∀ (i j : MaskIndex) (flip : Bool)
      (p : Fin n→GeneralStreetBlockParamDot),‖p‖≤3 →
      AnalyticAt ℝ (fun x=>(intrinsicTwoCenterProductChartDot C).chart
        (intrinsicRankPhysicalWordDot X Y swapped r i j flip x)) p := by
  obtain ⟨s,hs,hA⟩ := intrinsicRankOriginalSignedInnerWord_common_analytic_dot (n:=n) C X Y hX hY
  refine ⟨s/4,by positivity,?_⟩
  intro swapped r hr hrS i j flip p hp
  let K := intrinsicRankPhysicalTimeMapDot n r i j
  have hK : ‖K p‖<s := by
    calc
      ‖K p‖≤r*‖p‖ := intrinsicRankPhysicalTimeMap_norm_dot hr i j p
      _≤r*3 := mul_le_mul_of_nonneg_left hp hr.le
      _≤(s/4)*3 := mul_le_mul_of_nonneg_right hrS (by norm_num)
      _<s := by linarith
  have ha := (hA swapped flip (K p) hK).comp (K.analyticAt p)
  have heq : (fun x : Fin n→GeneralStreetBlockParamDot=>
      (intrinsicTwoCenterProductChartDot C).chart
        (intrinsicActualOrderedWordDot (intrinsicRankOriginalSignedLetterDot X Y swapped flip)
          (paperStreetScalarInnerWordDot n swapped) (K x)))=
      fun x=>(intrinsicTwoCenterProductChartDot C).chart
        (intrinsicRankPhysicalWordDot X Y swapped r i j flip x) := by
    funext x
    rw [intrinsicRankPhysicalWord_originalTime_eq_dot X Y swapped r i j flip x]
  rw [← heq]
  exact ha

#print axioms intrinsicSampledCommonReserveCount_mesh_independent_dot
#print axioms intrinsicRankOriginalSignedLetter_expr_dot
#print axioms intrinsicRankOriginalSignedWord_expr_dot
#print axioms intrinsicRankOriginalSignedInnerWord_common_analytic_dot
#print axioms intrinsicRankPhysicalTimeMap_norm_dot
#print axioms intrinsicRankPhysicalWord_originalTime_eq_dot
#print axioms intrinsicRankPhysicalWord_uniform_analytic_dot

end Wigner.Supplement51.Parametric
