module
public import WignerSupplementOneParameterActualCentralProductChartDot
public import WignerSupplementActualIntrinsicTwoAxisPositiveReserveGroupLoopsDot

@[expose] public section

/-! The actual two additive Street clocks, in the exact
multiplicative tagging needed by the intrinsic analytic group
chart. The existing literal mixed-axis reserve construction
provides the very same augmented generating curves; this
module only proves their genuine local analyticity and the
actual symmetric product identity. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Set Filter Wigner.SupplementPV Flandrin.Graph
open scoped Topology

def intrinsicTwoCenterClockChartDot :
    OpenPartialHomeomorph (Multiplicative (ℝ×ℝ)) (ℝ×ℝ) :=
  ((Homeomorph.ofAdd : (ℝ×ℝ) ≃ₜ Multiplicative (ℝ×ℝ)).symm).toOpenPartialHomeomorph

theorem intrinsicTwoCenterClockChart_source_dot :
    intrinsicTwoCenterClockChartDot.source=univ := rfl

theorem intrinsicTwoCenterClockChart_target_dot :
    intrinsicTwoCenterClockChartDot.target=univ := rfl

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The actual product chart, not a matrix realization. The
two central laws are true ordinary addition and negative in
the exact physical ℝ² center. -/
def intrinsicTwoCenterProductChartDot :
    PaperLocalAnalyticGroupChartDot (IntrinsicStreetAugmentedGroupDot G) (E×(ℝ×ℝ)) where
  chart := C.chart.prod intrinsicTwoCenterClockChartDot
  one_mem := by
    change (1:G)∈C.chart.source ∧ (1:Multiplicative (ℝ×ℝ))∈intrinsicTwoCenterClockChartDot.source
    rw [intrinsicTwoCenterClockChart_source_dot]
    exact ⟨C.one_mem,mem_univ _⟩
  chart_one := by
    change (C.chart 1,(1:Multiplicative (ℝ×ℝ)).toAdd)=(0:E×(ℝ×ℝ))
    exact Prod.ext C.chart_one rfl
  mul_analytic := by
    let Z := (E×(ℝ×ℝ))×(E×(ℝ×ℝ))
    let P₁ : Z→L[ℝ](E×(ℝ×ℝ)) := ContinuousLinearMap.fst ℝ _ _
    let P₂ : Z→L[ℝ](E×(ℝ×ℝ)) := ContinuousLinearMap.snd ℝ _ _
    let P : Z→L[ℝ](E×E) := ((ContinuousLinearMap.fst ℝ E (ℝ×ℝ)).comp P₁).prod
      ((ContinuousLinearMap.fst ℝ E (ℝ×ℝ)).comp P₂)
    let T₁ : Z→L[ℝ](ℝ×ℝ) := (ContinuousLinearMap.snd ℝ E (ℝ×ℝ)).comp P₁
    let T₂ : Z→L[ℝ](ℝ×ℝ) := (ContinuousLinearMap.snd ℝ E (ℝ×ℝ)).comp P₂
    have hP : AnalyticAt ℝ (fun z : E×E=>C.chart (C.chart.symm z.1*C.chart.symm z.2)) (P 0) := by
      rw [map_zero]
      exact C.mul_analytic
    have hM : AnalyticAt ℝ (fun z : Z=>C.chart (C.chart.symm z.1.1*C.chart.symm z.2.1)) 0 :=
      hP.comp (P.analyticAt 0)
    have hT : AnalyticAt ℝ (fun z : Z=>z.1.2+z.2.2) 0 := (T₁+T₂).analyticAt 0
    change AnalyticAt ℝ (fun z : Z=>(C.chart (C.chart.symm z.1.1*C.chart.symm z.2.1),z.1.2+z.2.2)) 0
    exact hM.prod hT
  inv_analytic := by
    let P : (E×(ℝ×ℝ))→L[ℝ]E := ContinuousLinearMap.fst ℝ E (ℝ×ℝ)
    let T : (E×(ℝ×ℝ))→L[ℝ](ℝ×ℝ) := ContinuousLinearMap.snd ℝ E (ℝ×ℝ)
    have hP : AnalyticAt ℝ (fun z : E=>C.chart ((C.chart.symm z)⁻¹)) (P 0) := by
      rw [map_zero]
      exact C.inv_analytic
    have hI : AnalyticAt ℝ (fun z : E×(ℝ×ℝ)=>C.chart ((C.chart.symm z.1)⁻¹)) 0 :=
      hP.comp (P.analyticAt 0)
    have hT : AnalyticAt ℝ (fun z : E×(ℝ×ℝ)=>-z.2) 0 := (-T).analyticAt 0
    change AnalyticAt ℝ (fun z : E×(ℝ×ℝ)=>(C.chart ((C.chart.symm z.1)⁻¹),-z.2)) 0
    exact hI.prod hT

theorem intrinsicTwoCenterProductChart_apply_dot (z : IntrinsicStreetAugmentedGroupDot G) :
    (intrinsicTwoCenterProductChartDot C).chart z=(C.chart z.1,z.2.toAdd) := rfl

theorem intrinsicTwoCenterProductChart_symm_apply_dot (z : E×(ℝ×ℝ)) :
    (intrinsicTwoCenterProductChartDot C).chart.symm z=(C.chart.symm z.1,Multiplicative.ofAdd z.2) := rfl

theorem intrinsicTwoCenterProductChart_source_dot (z : IntrinsicStreetAugmentedGroupDot G) :
    z∈(intrinsicTwoCenterProductChartDot C).chart.source ↔ z.1∈C.chart.source := by
  change (z.1∈C.chart.source ∧ z.2∈intrinsicTwoCenterClockChartDot.source) ↔ _
  rw [intrinsicTwoCenterClockChart_source_dot]
  simp only [mem_univ,and_true]

theorem intrinsicTwoCenterProductChart_target_dot (z : E×(ℝ×ℝ)) :
    z∈(intrinsicTwoCenterProductChartDot C).chart.target ↔ z.1∈C.chart.target := by
  change (z.1∈C.chart.target ∧ z.2∈intrinsicTwoCenterClockChartDot.target) ↔ _
  rw [intrinsicTwoCenterClockChart_target_dot]
  simp only [mem_univ,and_true]

/-- The actual original X curve lifted with its literal
physical time coordinate, in either physical coordinate order. -/
theorem intrinsicStreetAugmentedFirstCurve_analytic_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) (swapped : Bool) :
    PaperAnalyticGroupCurveDot (intrinsicTwoCenterProductChartDot C)
      (intrinsicStreetAugmentedFirstCurveDot X swapped) := by
  cases swapped
  · refine ⟨?_,?_,?_⟩
    · exact Prod.ext hX.identity rfl
    · exact hX.continuous.prodMk (continuous_ofAdd.comp (continuous_id.prodMk continuous_const))
    · change AnalyticAt ℝ (fun t : ℝ=>(C.chart (X t),(t,(0:ℝ)))) 0
      exact hX.analytic.prod (analyticAt_id.prod analyticAt_const)
  · refine ⟨?_,?_,?_⟩
    · exact Prod.ext hX.identity rfl
    · exact hX.continuous.prodMk (continuous_ofAdd.comp (continuous_const.prodMk continuous_id))
    · change AnalyticAt ℝ (fun t : ℝ=>(C.chart (X t),((0:ℝ),t))) 0
      exact hX.analytic.prod (analyticAt_const.prod analyticAt_id)

/-- Literal Y half curve: the central coordinate is HALF the
actual second-axis physical time, so the actual square has
exactly the full physical center. -/
theorem intrinsicStreetAugmentedHalfCurve_analytic_dot (Y : ℝ→G)
    (hY : PaperAnalyticGroupCurveDot C Y) (swapped : Bool) :
    PaperAnalyticGroupCurveDot (intrinsicTwoCenterProductChartDot C)
      (intrinsicStreetAugmentedHalfCurveDot Y swapped) := by
  have hA : AnalyticAt ℝ (fun t : ℝ=>t/2) 0 := by
    simpa only [div_eq_mul_inv,id] using!
      (analyticAt_id.mul (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ=>(2:ℝ)⁻¹) 0))
  have hc : Continuous (fun t : ℝ=>t/2) := continuous_id.div_const 2
  cases swapped
  · refine ⟨?_,?_,?_⟩
    · apply Prod.ext
      · exact hY.identity
      · change Multiplicative.ofAdd ((0:ℝ),(0:ℝ)/2)=Multiplicative.ofAdd ((0:ℝ),(0:ℝ))
        simp only [zero_div]
    · exact hY.continuous.prodMk (continuous_ofAdd.comp (continuous_const.prodMk hc))
    · change AnalyticAt ℝ (fun t : ℝ=>(C.chart (Y t),((0:ℝ),t/2))) 0
      exact hY.analytic.prod (analyticAt_const.prod hA)
  · refine ⟨?_,?_,?_⟩
    · apply Prod.ext
      · exact hY.identity
      · change Multiplicative.ofAdd ((0:ℝ)/2,(0:ℝ))=Multiplicative.ofAdd ((0:ℝ),(0:ℝ))
        simp only [zero_div]
    · exact hY.continuous.prodMk (continuous_ofAdd.comp (hc.prodMk continuous_const))
    · change AnalyticAt ℝ (fun t : ℝ=>(C.chart (Y t),(t/2,(0:ℝ)))) 0
      exact hY.analytic.prod (hA.prod analyticAt_const)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Actual both-order symmetric product equals precisely the
original augmented Street group factor. The physical axes
exchange under transpose, NOT the order of the dyadic indices.
The center is exactly the original input pair, not doubled. -/
theorem intrinsicStreetAugmentedSymmetricProduct_eq_dot (X Y : ℝ→G) (swapped : Bool)
    (p : ℝ×ℝ) :
    intrinsicStreetAugmentedHalfCurveDot Y swapped (if swapped then p.1 else p.2)*
      intrinsicStreetAugmentedFirstCurveDot X swapped (if swapped then p.2 else p.1)*
      intrinsicStreetAugmentedHalfCurveDot Y swapped (if swapped then p.1 else p.2)=
      intrinsicStreetAugmentDot (paperStreetActualProductCurveDot X Y swapped p,p) := by
  rcases p with ⟨x,y⟩
  cases swapped
  · apply Prod.ext
    · rfl
    · change Multiplicative.ofAdd (((0,y/2)+(x,0))+(0,y/2):ℝ×ℝ)=Multiplicative.ofAdd (x,y)
      apply congrArg Multiplicative.ofAdd
      apply Prod.ext <;> simp
  · apply Prod.ext
    · rfl
    · change Multiplicative.ofAdd (((x/2,0)+(0,y))+(x/2,0):ℝ×ℝ)=Multiplicative.ofAdd (x,y)
      apply congrArg Multiplicative.ofAdd
      apply Prod.ext <;> simp

#print axioms intrinsicTwoCenterClockChart_source_dot
#print axioms intrinsicTwoCenterClockChart_target_dot
#print axioms intrinsicTwoCenterProductChart_apply_dot
#print axioms intrinsicTwoCenterProductChart_symm_apply_dot
#print axioms intrinsicTwoCenterProductChart_source_dot
#print axioms intrinsicTwoCenterProductChart_target_dot
#print axioms intrinsicStreetAugmentedFirstCurve_analytic_dot
#print axioms intrinsicStreetAugmentedHalfCurve_analytic_dot
#print axioms intrinsicStreetAugmentedSymmetricProduct_eq_dot
end Wigner.Supplement51.Parametric
