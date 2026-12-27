module
public import WignerSupplementOneParameterActualIntrinsicAdjointCommutatorDot
public import WignerSupplementOneParameterActualMultivariateWordColumnJetsDot
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Tactic.Group

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology BigOperators

section Insertion
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Literal insertion into the actual group product a·z·b, in
the genuine local identity chart. The derivative will only be
used for the close group factors supplied by a real local collar. -/
def oneParamActualInsertChartDot (a b : G) (z : E) : E :=
  C.chart ((a*C.chart.symm z)*b)

/-- Joint real coordinate expression of the actual insertion,
analytic at the true identity triple by the already proved
literal chart product expression theorem. -/
def oneParamActualInsertCoordinateDot (z : (E×E)×E) : E :=
  C.chart ((C.chart.symm z.1.1*C.chart.symm z.2)*C.chart.symm z.1.2)

theorem oneParamActualInsertCoordinate_analytic_dot :
    AnalyticAt ℝ (oneParamActualInsertCoordinateDot C) (0:(E×E)×E) := by
  let X := (E×E)×E
  let P₁ : X→L[ℝ]E := (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.fst ℝ (E×E) E)
  let P₂ : X→L[ℝ]E := (ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.fst ℝ (E×E) E)
  let P₃ : X→L[ℝ]E := ContinuousLinearMap.snd ℝ (E×E) E
  have h₁ := oneParamChartExpr_symm_dot C (show P₁ 0=0 from map_zero P₁) (P₁.analyticAt (0:X))
  have h₂ := oneParamChartExpr_symm_dot C (show P₂ 0=0 from map_zero P₂) (P₂.analyticAt (0:X))
  have h₃ := oneParamChartExpr_symm_dot C (show P₃ 0=0 from map_zero P₃) (P₃.analyticAt (0:X))
  exact (oneParamChartExpr_mul_dot C (oneParamChartExpr_mul_dot C h₁ h₃) h₂).analytic

/-- Actual nearby group factors give analytic insertion at the
zero identity argument. Both group factors are in their genuine
chart source on the chosen neighborhood; the joint coordinate
analyticity is therefore an actual slice, not a totalized
chart inverse outside its domain. -/
theorem oneParamActualInsertChart_near_identity_analytic_dot :
    ∀ᶠ q in 𝓝 ((1:G),(1:G)),AnalyticAt ℝ (oneParamActualInsertChartDot C q.1 q.2) (0:E) := by
  have hChart : Tendsto C.chart (𝓝 (1:G)) (𝓝 (0:E)) := by
    simpa only [C.chart_one] using (C.chart.continuousAt C.one_mem).tendsto
  have hf : Tendsto (Prod.fst : G×G→G) (𝓝 ((1:G),(1:G))) (𝓝 (1:G)) :=
    continuous_fst.continuousAt.tendsto
  have hg : Tendsto (Prod.snd : G×G→G) (𝓝 ((1:G),(1:G))) (𝓝 (1:G)) :=
    continuous_snd.continuousAt.tendsto
  have hT : Tendsto (fun q : G×G=>(C.chart q.1,C.chart q.2))
      (𝓝 ((1:G),(1:G))) (𝓝 (0:E×E)) := by
    change Tendsto _ _ (𝓝 ((0:E),(0:E)))
    exact (hChart.comp hf).prodMk_nhds (hChart.comp hg)
  have hI : Tendsto (fun x : E×E=>(x,(0:E))) (𝓝 0) (𝓝 (0:(E×E)×E)) :=
    (ContinuousLinearMap.inl ℝ (E×E) E).continuous.continuousAt.tendsto
  have h := hI.eventually (oneParamActualInsertCoordinate_analytic_dot C).eventually_analyticAt
  filter_upwards [hT.eventually h,hf.eventually (C.chart.open_source.mem_nhds C.one_mem),
    hg.eventually (C.chart.open_source.mem_nhds C.one_mem)] with q hq ha hb
  have hL : AnalyticAt ℝ (fun z : E=>((C.chart q.1,C.chart q.2),z)) 0 :=
    analyticAt_const.prod analyticAt_id
  have hS : AnalyticAt ℝ
      (fun z : E=>oneParamActualInsertCoordinateDot C ((C.chart q.1,C.chart q.2),z)) 0 :=
    hq.comp (f := fun z : E=>((C.chart q.1,C.chart q.2),z)) (x := 0) hL
  change AnalyticAt ℝ (fun z : E=>C.chart
      ((C.chart.symm (C.chart q.1)*C.chart.symm z)*C.chart.symm (C.chart q.2))) 0 at hS
  rw [C.chart.left_inv ha,C.chart.left_inv hb] at hS
  exact hS

/-- Derivative of an actual group increment inserted between two
fixed actual group factors. Only genuine differentiability of the
insertion map at zero and actual local source membership of the
increment enter. -/
theorem oneParamActualInsertIncrement_hasDerivAt_dot (a b : G) (h : ℝ→G) (w : E)
    (hI : DifferentiableAt ℝ (oneParamActualInsertChartDot C a b) 0)
    (h₀ : h 0=1) (hc : ContinuousAt h 0)
    (hw : HasDerivAt (fun t=>C.chart (h t)) w 0) :
    HasDerivAt (fun t : ℝ=>C.chart ((a*h t)*b))
      (fderiv ℝ (oneParamActualInsertChartDot C a b) 0 w) 0 := by
  let H := fun t : ℝ=>C.chart (h t)
  have hH₀ : H 0=0 := by simp [H,h₀,C.chart_one]
  have hT : Tendsto h (𝓝 0) (𝓝 (1:G)) := by simpa only [h₀] using hc.tendsto
  have hS := hT.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have hd := hI.hasFDerivAt.comp_hasDerivAt_of_eq 0 hw hH₀.symm
  have he : (fun t : ℝ=>C.chart ((a*h t)*b))=ᶠ[𝓝 0]
      oneParamActualInsertChartDot C a b ∘ H := by
    filter_upwards [hS] with t ht
    change C.chart ((a*h t)*b)=C.chart ((a*C.chart.symm (C.chart (h t)))*b)
    rw [C.chart.left_inv ht]
  exact hd.congr_of_eventuallyEq he

/-- The actual common coordinate tangent map for motion and word
derivatives. No ambient inverse is taken: it is simply the true
insertion derivative following the fixed ambient tangent
equivalence and the same actual held-frame synthesis. -/
def oneParamActualMovingChartVDot {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : F→L[ℝ](Fin m→ℝ)) (a b : G) : F→L[ℝ]E :=
  (fderiv ℝ (oneParamActualInsertChartDot C a b) 0).comp
    (e.symm.toContinuousLinearMap.comp S)

theorem oneParamActualMovingChartV_reconstruct_dot {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (S : F→L[ℝ](Fin m→ℝ)) (a b : G) (w : E) (v : F) (hv : e w=S v) :
    oneParamActualMovingChartVDot C e S a b v =
      fderiv ℝ (oneParamActualInsertChartDot C a b) 0 w := by
  change fderiv ℝ (oneParamActualInsertChartDot C a b) 0 (e.symm (S v)) = _
  rw [←hv,e.symm_apply_apply]

end Insertion

/-- Assemble literal normalized columns as a true continuous
linear map of the free real directions. No dimension-dependent
inverse or hidden derivative enters this synthesis. -/
def oneParamWordColumnMapDot {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (cols : Fin N→F) : (Fin N→ℝ)→L[ℝ]F :=
  ∑ i : Fin N,(ContinuousLinearMap.proj i).smulRight (cols i)

theorem oneParamWordColumnMap_apply_dot {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (cols : Fin N→F) (v : Fin N→ℝ) :
    oneParamWordColumnMapDot cols v=∑ i : Fin N,v i • cols i := by
  simp only [oneParamWordColumnMapDot,FunLike.coe_sum,Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.proj_apply]

theorem oneParamWordColumnMap_single_dot {N : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (cols : Fin N→F) (i : Fin N) :
    oneParamWordColumnMapDot cols (Pi.single i (1:ℝ))=cols i := by
  classical
  rw [oneParamWordColumnMap_apply_dot,Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

section Moving
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) {m N : ℕ}
  (e : E ≃L[ℝ] (Fin m→ℝ)) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual group insertion is the *same* for the reserve motion
left-body and the word right-body. This proves the true shared
V factorization without a faithful representation, subgroup,
uniform inverse, or presumed translation differential identity.

For Q(s,x)=chart(h(s) W(x)), the true group equalities are
h(s+z) W(x)=h(s) [h(s)⁻¹ h(s+z)] W(x)
and h(s) W(x+z eᵢ)=h(s) [W(x+z eᵢ) W(x)⁻¹] W(x).
Hence both derivatives are the same real insertion derivative.
The full free-coordinate Fréchet derivative then follows from
its actual partial directions on the standard finite basis. -/
theorem oneParamActualMovingEndpoint_differentials_dot
    (h : ℝ→G) (W : (Fin N→ℝ)→G) (s : ℝ) (x : Fin N→ℝ)
    (S : F→L[ℝ](Fin m→ℝ)) (u : F) (cols : Fin N→F)
    (w : E) (wv : Fin N→E)
    (hIns : DifferentiableAt ℝ (oneParamActualInsertChartDot C (h s) (W x)) 0)
    (hc : ContinuousAt h s) (hWc : ContinuousAt W x)
    (hQ : DifferentiableAt ℝ (fun y=>C.chart (h s*W y)) x)
    (hLeft : HasDerivAt (fun z : ℝ=>C.chart ((h s)⁻¹*h (s+z))) w 0)
    (hRight : ∀ i : Fin N,HasDerivAt
      (fun z : ℝ=>C.chart (W (x+z • Pi.single i (1:ℝ))*(W x)⁻¹)) (wv i) 0)
    (hU : e w=S u) (hCols : ∀ i,e (wv i)=S (cols i)) :
    let V := oneParamActualMovingChartVDot C e S (h s) (W x)
    HasDerivAt (fun y : ℝ=>C.chart (h y*W x)) (V u) s ∧
      fderiv ℝ (fun y=>C.chart (h s*W y)) x=V.comp (oneParamWordColumnMapDot cols) := by
  let V := oneParamActualMovingChartVDot C e S (h s) (W x)
  let Q := fun (a : ℝ) (y : Fin N→ℝ)=>C.chart (h a*W y)
  let K := fun z : ℝ=>(h s)⁻¹*h (s+z)
  have hK₀ : K 0=1 := by simp [K]
  have hs : ContinuousAt (fun z : ℝ=>s+z) 0 := continuousAt_const.add continuousAt_id
  have hc' : ContinuousAt h (s+0) := by simpa only [add_zero] using hc
  have hKc : ContinuousAt K 0 := continuousAt_const.mul (hc'.comp hs)
  have hL := oneParamActualInsertIncrement_hasDerivAt_dot C (h s) (W x) K w hIns hK₀ hKc hLeft
  have hEqL : (fun z : ℝ=>C.chart ((h s*K z)*W x))=fun z=>Q (s+z) x := by
    funext z
    congr 1
    dsimp only [K,Q]
    group
  rw [hEqL] at hL
  have hShift : HasDerivAt (fun y : ℝ=>y-s) 1 s := (hasDerivAt_id s).sub_const s
  have hLs := hL.scomp_of_eq s hShift (by simp)
  have hEq : ((fun z : ℝ=>Q (s+z) x)∘(fun y : ℝ=>y-s))=fun y=>Q y x := by
    funext y
    change Q (s+(y-s)) x=Q y x
    rw [add_comm s (y-s),sub_add_cancel]
  have hVL : V u=fderiv ℝ (oneParamActualInsertChartDot C (h s) (W x)) 0 w :=
    oneParamActualMovingChartV_reconstruct_dot C e S (h s) (W x) w u hU
  have hTime : HasDerivAt (fun y=>Q y x) (V u) s := by
    rw [hVL]
    simpa only [hEq,one_smul] using hLs
  have hColumn (i : Fin N) : fderiv ℝ (Q s) x (Pi.single i (1:ℝ))=V (cols i) := by
    let Y := fun z : ℝ=>x+z • Pi.single i (1:ℝ)
    let H := fun z : ℝ=>W (Y z)*(W x)⁻¹
    have hY₀ : Y 0=x := by simp [Y]
    have hY : HasDerivAt Y (Pi.single i (1:ℝ)) 0 := by
      simpa only [Y,id,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (Pi.single i (1:ℝ))).const_add x
    have hH₀ : H 0=1 := by simp [H,hY₀]
    have hW' : ContinuousAt W (Y 0) := by rw [hY₀]; exact hWc
    have hHc : ContinuousAt H 0 := (hW'.comp hY.continuousAt).mul continuousAt_const
    have hR := oneParamActualInsertIncrement_hasDerivAt_dot C (h s) (W x) H (wv i)
      hIns hH₀ hHc (hRight i)
    have hrEq : (fun z : ℝ=>C.chart ((h s*H z)*W x))=fun z=>Q s (Y z) := by
      funext z
      congr 1
      dsimp only [H,Q]
      group
    rw [hrEq] at hR
    have hD : HasFDerivAt (Q s) (fderiv ℝ (Q s) x) x := hQ.hasFDerivAt
    have hD' := hD.comp_hasDerivAt_of_eq 0 hY hY₀.symm
    have hVR : V (cols i)=fderiv ℝ (oneParamActualInsertChartDot C (h s) (W x)) 0 (wv i) :=
      oneParamActualMovingChartV_reconstruct_dot C e S (h s) (W x) (wv i) (cols i) (hCols i)
    exact (hD'.unique hR).trans hVR.symm
  refine ⟨hTime,?_⟩
  apply ContinuousLinearMap.ext
  intro v
  have hv : ∑ i : Fin N,v i • Pi.single i (1:ℝ)=v := by
    simpa only [Pi.basisFun_apply,Pi.basisFun_repr] using (Pi.basisFun ℝ (Fin N)).sum_repr v
  change fderiv ℝ (Q s) x v=(V.comp (oneParamWordColumnMapDot cols)) v
  rw [←hv]
  simp only [map_sum,map_smul,ContinuousLinearMap.comp_apply,oneParamWordColumnMap_single_dot,hColumn]

end Moving

#check oneParamActualInsertChartDot
#print axioms oneParamActualInsertChartDot
#check oneParamActualInsertCoordinateDot
#print axioms oneParamActualInsertCoordinateDot
#check oneParamActualInsertCoordinate_analytic_dot
#print axioms oneParamActualInsertCoordinate_analytic_dot
#check oneParamActualInsertChart_near_identity_analytic_dot
#print axioms oneParamActualInsertChart_near_identity_analytic_dot
#check oneParamActualInsertIncrement_hasDerivAt_dot
#print axioms oneParamActualInsertIncrement_hasDerivAt_dot
#check oneParamActualMovingChartVDot
#print axioms oneParamActualMovingChartVDot
#check oneParamActualMovingChartV_reconstruct_dot
#print axioms oneParamActualMovingChartV_reconstruct_dot
#check oneParamWordColumnMapDot
#print axioms oneParamWordColumnMapDot
#check oneParamWordColumnMap_apply_dot
#print axioms oneParamWordColumnMap_apply_dot
#check oneParamWordColumnMap_single_dot
#print axioms oneParamWordColumnMap_single_dot
#check oneParamActualMovingEndpoint_differentials_dot
#print axioms oneParamActualMovingEndpoint_differentials_dot

end Wigner.Supplement51.Parametric
