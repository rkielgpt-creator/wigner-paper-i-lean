module
public import WignerSupplementOneParameterFrozenActualBracketTableDot
public import WignerSupplementOneParameterIndexedFrozenAnalyticChartsDot
public import WignerSupplementMultivariateActualNormalizedPrefixTimeChartDot
public import WignerSupplementMultivariateActualIntrinsicLineCompactAnalyticDataDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV Wigner.SupplementPV.AnalyticGerms
  Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators ContDiff

section FrozenChart
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {m : ℕ}
  {B : (Fin m→ℝ)→L[ℝ](Fin m→ℝ)→L[ℝ](Fin m→ℝ)}
  {F : X→ℝ→Fin m→ℝ} {p : X}
  (u : X) (hF : ContDiffAt ℝ ∞ (F u) 0)

/-- The spare old full-prefix weighted chart is the literal
restriction of the genuine normalized full-prefix original
analytic chart. Its radius is exactly the original chart radius;
the coefficient is truly one at time zero for all dummy values. -/
def oneParamFrozenActualWeightedChartDot
    (C : PaperMultiNormalizedPrefixTimeChartDot F p)
    (hu : u∈Metric.closedBall p C.radius) :
    OneParamWeightedChartDot (fun t _=>F u t) 0 := by
  refine {
    level:=C.level
    coeff:=fun j t _=>C.coeff j (u,t)
    radius:=C.radius
    radius_pos:=C.positive
    normalized:=fun j _=>C.normalized j u
    analytic_neighborhood:=?_
    identity:=?_ }
  · intro j z hz
    have hz' : ‖z.1‖≤C.radius := (le_max_left _ _).trans (show ‖z‖≤C.radius from by
      simpa only [Metric.mem_closedBall,dist_zero_right] using hz)
    have hm : (u,z.1)∈Metric.closedBall (p,(0:ℝ)) C.radius := by
      rw [Metric.mem_closedBall,Prod.dist_eq,dist_zero_right]
      exact max_le (show dist u p≤C.radius from hu) hz'
    have hL : AnalyticAt ℝ (fun q : ℝ×ℝ=>(u,q.1)) z :=
      analyticAt_const.prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).analyticAt z)
    exact (C.analyticNeighborhood j _ hm).comp (f := fun q : ℝ × ℝ => (u, q.1)) (x := z) hL
  · intro t y ht hy k
    have ht' : t∈Metric.closedBall (0:ℝ) C.radius := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht
    have hc := congrFun (C.identity u t hu ht') k
    have hCoeff (j : ℕ) : ordinaryTaylorCoeffDot (fun s=>F u s k) j=
        ordinaryTaylorCoeffDot (F u) j k :=
      ordinaryTaylorCoeff_clm_comp_dot (ContinuousLinearMap.proj k) (F u) j hF
    change F u t k=∑ j : Finset.range (C.level+1),
      t^j.1*C.coeff j (u,t)*ordinaryTaylorCoeffDot (fun s=>F u s k) j.1
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hc
    rw [hc]
    apply Finset.sum_congr rfl
    intro j _
    rw [hCoeff j.1]
    ring

variable (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (hu : u∈Metric.closedBall p D.radius)
    (P : PaperMultiNormalizedPrefixTimeChartDot F p)
    (hP : P.radius=D.body.radius)

/-- Full exact old word/body chart in the frozen physical fiber.
Both the selected original finite chart and the actual normalized
scalar coefficient functions are from the SAME original Jia
local analytic data; the dummy chart is never independently
selected. All spare fields are true and the radius is unchanged. -/
def oneParamFrozenActualWordBodyChartDot :
    OneParamWordBodyChartDot (fun t _=>F u t) 0 B := by
  classical
  let T := oneParamFrozenActualBracketTableDot D u hu hF
  have huP : u∈Metric.closedBall p P.radius := by
    rw [hP]
    exact (show dist u p≤D.radius from hu).trans D.leBody
  let C := oneParamFrozenActualWeightedChartDot u hF P huP
  let q := oneParamFrozenSelectedWordEquivDot D.degreeData.selected
  let b (k : T.indices) (δ t _ : ℝ) :=
    paperMultiLineBodyScalarCoeffDot D (q k) ((u,δ),t)
  let Q : Set (ℝ×(ℝ×ℝ)) := Icc (0:ℝ) 1 ×ˢ Metric.closedBall (0:ℝ×ℝ) D.radius
  have hAnal (k : T.indices) (z : ℝ×(ℝ×ℝ)) (hz : z∈Q) :
      AnalyticAt ℝ (fun x : ℝ×(ℝ×ℝ)=>b k x.1 x.2.1 x.2.2) z := by
    have ht : z.2.1∈Metric.closedBall (0:ℝ) D.radius := by
      have h := hz.2
      rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def] at h
      rw [Metric.mem_closedBall,dist_zero_right]
      exact (le_max_left _ _).trans h
    have hδ : z.1∈Icc (0:ℝ) 1 := hz.1
    let U : (ℝ×(ℝ×ℝ))→L[ℝ]ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
    let V : (ℝ×(ℝ×ℝ))→L[ℝ]ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))
    have hL : AnalyticAt ℝ (fun x : ℝ×(ℝ×ℝ)=>((u,x.1),x.2.1)) z :=
      (analyticAt_const.prod (U.analyticAt z)).prod (V.analyticAt z)
    exact (paperMultiLineBodyScalarCoeff_analyticAt_dot D (q k) ((u,z.1),z.2.1) hu hδ ht).comp (f := fun x : ℝ × (ℝ × ℝ) => ((u,x.1),x.2.1)) (x := z) hL
  refine {
    table:=T
    bodyChart:=C
    radius:=D.radius
    coeff:=b
    radius_pos:=D.positive
    radius_table:=le_rfl
    radius_body:=by change D.radius≤P.radius; rw [hP]; exact D.leBody
    identity:=?_
    analytic_neighborhood:=hAnal
    jets:=?_ }
  · intro δ hδ t y ht hy l
    have ht' : t∈Metric.closedBall (0:ℝ) D.radius := by
      simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs] using ht
    have h := congrFun (paperMultiLineBodyScalarCoeff_exact_dot D u δ t hu hδ ht') l
    change δ*F u (δ*t) l=
      ∑ k : T.indices,b k δ t y*
        (δ^oneParamBracketWordDegreeDot k.1*oneParamLineBracketWordDot (fun s _=>F u s) B k.1 (y+0) l)
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    rw [h]
    calc
      _=∑ k : T.indices,paperMultiLineBodyScalarCoeffDot D (q k) ((u,δ),t)*
          (δ^paperMultiLineWordWeightDot (q k).1*paperMultiLinePureWordEvalDot B F (q k).1 u l) :=
        (q.sum_comp (fun k => paperMultiLineBodyScalarCoeffDot D k ((u,δ),t) * (δ^paperMultiLineWordWeightDot k.1 * paperMultiLinePureWordEvalDot B F k.1 u l))).symm
      _=_ := by
        apply Finset.sum_congr rfl
        intro k _
        rw [oneParamFrozenSelectedWordEquiv_degree_dot D.degreeData.selected k,
          oneParamFrozenOldWord_native_eval_dot (B:=B) (F:=F) u hF k.1 (y+0)]; rfl
  · intro n
    have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hEach (k : T.indices) :
        ∃ M : ℝ,0≤M ∧ ∀ z∈Q,
          ‖iteratedFDeriv ℝ n (fun x : ℝ×(ℝ×ℝ)=>b k x.1 x.2.1 x.2.2) z‖≤M := by
      let a := fun z=>‖iteratedFDeriv ℝ n (fun x : ℝ×(ℝ×ℝ)=>b k x.1 x.2.1 x.2.2) z‖
      have ha : ContinuousOn a Q := by
        intro z hz
        have hd : ContDiffAt ℝ ∞ (fun x : ℝ×(ℝ×ℝ)=>b k x.1 x.2.1 x.2.2) z :=
          (hAnal k z hz).contDiffAt
        exact (hd.continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
      obtain ⟨M,hM⟩ := hQ.bddAbove_image ha
      exact ⟨max 0 M,le_max_left _ _,fun z hz=>
        (hM ⟨z,hz,rfl⟩).trans (le_max_right _ _)⟩
    let M (k : T.indices) := (hEach k).choose
    have hM (k : T.indices) := (hEach k).choose_spec
    refine ⟨∑ k,M k,Finset.sum_nonneg (fun k _=>(hM k).1),?_⟩
    intro k z hz
    exact ((hM k).2 z hz).trans (Finset.single_le_sum (fun j _=>(hM j).1) (Finset.mem_univ k))

theorem oneParamFrozenActualWordBodyChart_indices_dot :
    (oneParamFrozenActualWordBodyChartDot u hF D hu P hP).table.indices=
      oneParamFrozenSelectedWordsDot D.degreeData.selected := rfl

theorem oneParamFrozenActualWordBodyChart_radius_dot :
    (oneParamFrozenActualWordBodyChartDot u hF D hu P hP).radius=D.radius := rfl

theorem oneParamFrozenActualWordBodyChart_coeff_dot
    (k : (oneParamFrozenActualWordBodyChartDot u hF D hu P hP).table.indices) (δ t y : ℝ) :
    (oneParamFrozenActualWordBodyChartDot u hF D hu P hP).coeff k δ t y=
      paperMultiLineBodyScalarCoeffDot D
        (oneParamFrozenSelectedWordEquivDot D.degreeData.selected k) ((u,δ),t) := rfl

end FrozenChart

section ActualCompact
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E) {m : ℕ} (e : E≃L[ℝ](Fin m→ℝ))
  (g : X→ℝ→G) (K : Set X)

/-- The actual arbitrary finite-dimensional parameter family supplies
the full frozen chart data from genuine compact original-module
finite generation. Choose one finite original-word/tag cover in
fixed ambient coordinates, preserve every actual word label and
scalar coefficient under freezing, and transfer its exact same
common radius and geometric/bracket constants. No per-parameter
existential uniformity, no new finite generating set after this
selection, and no rank or scalar premise. -/
theorem oneParamActualIndexedFrozenAnalyticCharts_exists_dot (hK : IsCompact K)
    (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ tags : Finset K,Nonempty (OneParamIndexedFrozenAnalyticChartsDot (I:=tags) C e g K) := by
  classical
  let F (u : X) (t : ℝ) := oneParamGenericLineBodyCoordinateDot C g e.toContinuousLinearMap t u
  let B := oneParamActualChartCoordinateBracketDot C e
  have hF (u : X) (hu : u∈K) : AnalyticAt ℝ (fun z : X×ℝ=>F z.1 z.2) (u,0) :=
    (e.toContinuousLinearMap.analyticAt _).comp
      (paperMultiActualIntrinsicLineVelocity_analyticAt_dot C K g hg u hu)
  have hSlice (u : K) : ContDiffAt ℝ ∞ (F u.1) 0 :=
    ((hF u.1 u.2).comp (f := fun z : ℝ => (u.1,z)) (x := 0) (analyticAt_const.prod analyticAt_id)).contDiffAt
  obtain ⟨D⟩ := paperMultiLineCompactAnalyticData_exists_dot B F K hK hF
  let tag (u : K) : D.tags := (D.cover u.1 u.2).choose
  have hNear (u : K) : u.1∈Metric.closedBall (tag u).1.1 (D.chart (tag u)).radius :=
    Metric.ball_subset_closedBall (D.cover u.1 u.2).choose_spec
  let P (a : D.tags) := (paperMultiLocalTimeExpansion_normalized_prefix_dot F a.1.1 (D.chart a).body).choose
  have hP (a : D.tags) : (P a).radius=(D.chart a).body.radius :=
    (paperMultiLocalTimeExpansion_normalized_prefix_dot F a.1.1 (D.chart a).body).choose_spec
  let A (u : K) := oneParamFrozenActualWordBodyChartDot u.1 (hSlice u) (D.chart (tag u))
    (hNear u) (P (tag u)) (hP (tag u))
  refine ⟨D.tags,⟨{
    tag:=tag
    words:=fun a=>oneParamFrozenSelectedWordsDot (D.chart a).degreeData.selected
    chart:=A
    selected_eq:=fun _=>rfl
    radius:=D.timeRadius
    radius_pos:=D.timeRadius_pos
    radius_le:=fun u=>D.timeRadius_le (tag u)
    bracketConstant:=D.bracketConstant
    bodyConstant:=D.bodyConstant
    bodyBase:=D.bodyBase
    bracket_nonneg:=D.bracketConstant_nonneg
    body_nonneg:=D.bodyConstant_nonneg
    base_ge:=D.bodyBase_ge
    bracket_bound:=?_
    body_geometric:=?_ }⟩⟩
  · intro u i j k
    exact D.bracketBound (tag u) _ _ _ u.1 (hNear u)
  · intro u δ hδ t ht k n
    have ht' : t∈Metric.closedBall (0:ℝ) (D.chart (tag u)).radius := by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs]
      exact ht.trans (D.timeRadius_le (tag u))
    have hm : ((u.1,δ),t)∈paperMultiLinePhysicalCollarDot (D.chart (tag u)) :=
      ⟨⟨hNear u,hδ⟩,ht'⟩
    exact D.bodyGeom (tag u) _ _ hm n

end ActualCompact

#check oneParamFrozenActualWeightedChartDot
#print axioms oneParamFrozenActualWeightedChartDot
#check oneParamFrozenActualWordBodyChartDot
#print axioms oneParamFrozenActualWordBodyChartDot
#check oneParamFrozenActualWordBodyChart_indices_dot
#print axioms oneParamFrozenActualWordBodyChart_indices_dot
#check oneParamFrozenActualWordBodyChart_radius_dot
#print axioms oneParamFrozenActualWordBodyChart_radius_dot
#check oneParamFrozenActualWordBodyChart_coeff_dot
#print axioms oneParamFrozenActualWordBodyChart_coeff_dot
#check oneParamActualIndexedFrozenAnalyticCharts_exists_dot
#print axioms oneParamActualIndexedFrozenAnalyticCharts_exists_dot

end Wigner.Supplement51.Parametric
