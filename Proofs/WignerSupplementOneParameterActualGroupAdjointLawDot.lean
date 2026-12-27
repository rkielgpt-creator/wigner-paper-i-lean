module
public import WignerSupplementOneParameterActualChartAdjointDot
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Congr

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Literal conjugation by an actual group element, with the
variable argument in the identity chart. -/
def oneParamActualGroupConjugationDot (a : G) (y : E) : E :=
  C.chart ((a*C.chart.symm y)*a⁻¹)

theorem oneParamActualGroupConjugation_zero_dot (a : G) :
    oneParamActualGroupConjugationDot C a 0 = 0 := by
  obtain ⟨_,he⟩ := paper_chart_identity C
  simp [oneParamActualGroupConjugationDot,he,C.chart_one]

/-- At a fixed actual group element, conjugating nearby identity
coordinates gives actual group elements in the source of the chart.
This follows from genuine group continuity and the chart inverse
at zero, not from a totalized inverse identity. -/
theorem oneParamActualGroupConjugation_source_dot (a : G) :
    ∀ᶠ y in 𝓝 (0:E), (a*C.chart.symm y)*a⁻¹ ∈ C.chart.source := by
  obtain ⟨ht,he⟩ := paper_chart_identity C
  have hC : ContinuousAt (fun y : E => (a*C.chart.symm y)*a⁻¹) 0 :=
    (continuousAt_const.mul (C.chart.continuousAt_symm ht)).mul continuousAt_const
  have h₀ : (a*C.chart.symm (0:E))*a⁻¹ = 1 := by simp [he]
  have hT : Tendsto (fun y : E => (a*C.chart.symm y)*a⁻¹) (𝓝 0) (𝓝 (1:G)) := by
    simpa only [h₀] using hC.tendsto
  exact hT.eventually (C.chart.open_source.mem_nhds C.one_mem)

/-- Actual conjugation of a product is composition, on a
genuine neighborhood in which the inner conjugated point lies in
the source of the chart. -/
theorem oneParamActualGroupConjugation_mul_eventually_dot (a b : G) :
    oneParamActualGroupConjugationDot C (a*b) =ᶠ[𝓝 (0:E)]
      oneParamActualGroupConjugationDot C a ∘ oneParamActualGroupConjugationDot C b := by
  filter_upwards [oneParamActualGroupConjugation_source_dot C b] with y hy
  change C.chart (((a*b)*C.chart.symm y)*(a*b)⁻¹) =
    C.chart ((a*C.chart.symm (C.chart ((b*C.chart.symm y)*b⁻¹)))*a⁻¹)
  rw [C.chart.left_inv hy]
  congr 1
  simp only [mul_inv_rev,mul_assoc]

/-- Actual adjoint of a group element is the real Fréchet derivative
of its literal conjugation at the identity coordinate. Differentiability
is proved or supplied locally before any group-action law is used. -/
def oneParamActualGroupAdDot (a : G) : E →L[ℝ] E :=
  fderiv ℝ (oneParamActualGroupConjugationDot C a) 0

theorem oneParamActualGroupAd_one_dot :
    oneParamActualGroupAdDot C (1:G) = ContinuousLinearMap.id ℝ E := by
  obtain ⟨ht,_⟩ := paper_chart_identity C
  have he : oneParamActualGroupConjugationDot C (1:G) =ᶠ[𝓝 (0:E)] id := by
    filter_upwards [C.chart.open_target.mem_nhds ht] with y hy
    simp [oneParamActualGroupConjugationDot,C.chart.right_inv hy]
  exact ((hasFDerivAt_id (𝕜:=ℝ) (0:E)).congr_of_eventuallyEq he).fderiv

theorem oneParamActualGroupConjugation_mul_hasFDerivAt_dot {a b : G}
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (hb : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C b) 0) :
    HasFDerivAt (oneParamActualGroupConjugationDot C (a*b))
      ((oneParamActualGroupAdDot C a).comp (oneParamActualGroupAdDot C b)) 0 := by
  have ha' : HasFDerivAt (oneParamActualGroupConjugationDot C a) (oneParamActualGroupAdDot C a)
      (oneParamActualGroupConjugationDot C b 0) := by
    rw [oneParamActualGroupConjugation_zero_dot]
    exact ha.hasFDerivAt
  have hd := ha'.comp (0:E) hb.hasFDerivAt
  exact hd.congr_of_eventuallyEq (oneParamActualGroupConjugation_mul_eventually_dot C a b)

/-- On actual differentiable conjugations the adjoint is the ordered
group homomorphism. The proof uses the true local composition, not
matrix multiplication in a substituted finite-dimensional group. -/
theorem oneParamActualGroupAd_mul_dot {a b : G}
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (hb : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C b) 0) :
    oneParamActualGroupAdDot C (a*b) =
      (oneParamActualGroupAdDot C a).comp (oneParamActualGroupAdDot C b) :=
  (oneParamActualGroupConjugation_mul_hasFDerivAt_dot C ha hb).fderiv

theorem oneParamActualGroupAd_inv_left_dot {a : G}
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a⁻¹) 0) :
    (oneParamActualGroupAdDot C a⁻¹).comp (oneParamActualGroupAdDot C a) =
      ContinuousLinearMap.id ℝ E := by
  rw [←oneParamActualGroupAd_mul_dot C hi ha]
  simpa only [inv_mul_cancel] using oneParamActualGroupAd_one_dot C

theorem oneParamActualGroupConjugation_near_chart_differentiable_dot :
    ∀ᶠ x in 𝓝 (0:E), DifferentiableAt ℝ
      (oneParamActualGroupConjugationDot C (C.chart.symm x)) 0 := by
  have ht : Tendsto (fun x : E => (x,0)) (𝓝 0) (𝓝 (0:E×E)) :=
    (ContinuousLinearMap.inl ℝ E E).continuous.continuousAt.tendsto
  filter_upwards [ht.eventually (oneParamActualChartConjugation_analytic_dot C).eventually_analyticAt] with x hx
  have hL : AnalyticAt ℝ (fun y : E => (x,y)) 0 := analyticAt_const.prod analyticAt_id
  have h : AnalyticAt ℝ (fun y : E => oneParamActualChartConjugationDot C (x,y)) 0 :=
    hx.comp (x := 0) (f := fun y : E => (x,y)) hL
  exact h.differentiableAt

theorem oneParamActualGroupAd_eq_chart_eventually_dot :
    (fun x : E => oneParamActualGroupAdDot C (C.chart.symm x)) =ᶠ[𝓝 0]
      oneParamActualChartAdDot C :=
  (oneParamActualChartAd_eq_partial_dot C).symm

/-- True derivative of the adjoint along an actual increment h
through identity, multiplied on the left by a fixed differentiable
actual group element a. The increment's true chart derivative w
is its only velocity input. The output is the actual adjoint ODE
at the physical group element, in the real chart tangent space. -/
theorem oneParamActualGroupAd_along_increment_dot (a : G) (h : ℝ→G) (w : E)
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (h₀ : h 0 = 1) (hc : ContinuousAt h 0)
    (hw : HasDerivAt (fun s : ℝ => C.chart (h s)) w 0) :
    HasDerivAt (fun s : ℝ => oneParamActualGroupAdDot C (a*h s))
      ((oneParamActualGroupAdDot C a).comp (oneParamActualChartBracketDot C w)) 0 := by
  let H := fun s : ℝ => C.chart (h s)
  have hH₀ : H 0 = 0 := by simp [H,h₀,C.chart_one]
  have hT : Tendsto H (𝓝 0) (𝓝 (0:E)) := by
    have h := (show HasDerivAt H w 0 from hw).continuousAt.tendsto
    rwa [hH₀] at h
  have htG : Tendsto h (𝓝 0) (𝓝 (1:G)) := by simpa only [h₀] using hc.tendsto
  have hSource : ∀ᶠ s in 𝓝 (0:ℝ), h s ∈ C.chart.source :=
    htG.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have hDiff : ∀ᶠ s in 𝓝 (0:ℝ), DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (h s)) 0 := by
    filter_upwards [hT.eventually (oneParamActualGroupConjugation_near_chart_differentiable_dot C),
      hSource] with s hs hsrc
    change DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (C.chart.symm (C.chart (h s)))) 0 at hs
    rwa [C.chart.left_inv hsrc] at hs
  have hEq : (fun s : ℝ => oneParamActualGroupAdDot C (h s)) =ᶠ[𝓝 0]
      fun s => oneParamActualChartAdDot C (H s) := by
    filter_upwards [(oneParamActualGroupAd_eq_chart_eventually_dot C).comp_tendsto hT,
      hSource] with s hs hsrc
    change oneParamActualGroupAdDot C (C.chart.symm (C.chart (h s))) =
      oneParamActualChartAdDot C (H s) at hs
    rwa [C.chart.left_inv hsrc] at hs
  have hAd : HasFDerivAt (oneParamActualChartAdDot C) (oneParamActualChartBracketDot C) (0:E) :=
    (oneParamActualChartAd_analytic_dot C).differentiableAt.hasFDerivAt
  have hd : HasDerivAt (oneParamActualChartAdDot C ∘ H) (oneParamActualChartBracketDot C w) 0 :=
    hAd.comp_hasDerivAt_of_eq 0 hw hH₀.symm
  let L : (E→L[ℝ]E) →L[ℝ] (E→L[ℝ]E) :=
    ContinuousLinearMap.postcomp E (oneParamActualGroupAdDot C a)
  have hD := L.hasFDerivAt.comp_hasDerivAt 0 hd
  have he : (fun s : ℝ => oneParamActualGroupAdDot C (a*h s)) =ᶠ[𝓝 0]
      L ∘ (oneParamActualChartAdDot C ∘ H) := by
    filter_upwards [hDiff,hEq] with s hs he
    change oneParamActualGroupAdDot C (a*h s) =
      (oneParamActualGroupAdDot C a).comp (oneParamActualChartAdDot C (H s))
    rw [oneParamActualGroupAd_mul_dot C ha hs,he]
  exact hD.congr_of_eventuallyEq he

/-- The preceding identity along a genuine increment is the
physical-time derivative of the actual adjoint field of a true
group-valued curve. No assumption that the curve is a one-parameter
subgroup or that its body is constant. -/
theorem oneParamActualGroupAd_curve_derivative_dot (g : ℝ→G) (t : ℝ) (w : E)
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g t)) 0)
    (hc : ContinuousAt g t)
    (hw : HasDerivAt (fun s : ℝ=>C.chart ((g t)⁻¹*g (t+s))) w 0) :
    HasDerivAt (fun s : ℝ=>oneParamActualGroupAdDot C (g s))
      ((oneParamActualGroupAdDot C (g t)).comp (oneParamActualChartBracketDot C w)) t := by
  let h := fun s : ℝ => (g t)⁻¹*g (t+s)
  have h₀ : h 0 = 1 := by simp [h]
  have hs : ContinuousAt (fun s : ℝ => t+s) 0 := continuousAt_const.add continuousAt_id
  have hc' : ContinuousAt g (t+(0:ℝ)) := by simpa only [add_zero] using hc
  have hh : ContinuousAt h 0 := continuousAt_const.mul (hc'.comp hs)
  have hd := oneParamActualGroupAd_along_increment_dot C (g t) h w ha h₀ hh hw
  have he : (fun s : ℝ => oneParamActualGroupAdDot C (g t*h s)) =
      fun s => oneParamActualGroupAdDot C (g (t+s)) := by
    funext s
    simp [h]
  rw [he] at hd
  have hShift : HasDerivAt (fun s : ℝ=>s-t) 1 t := (hasDerivAt_id t).sub_const t
  have hD := hd.scomp_of_eq t hShift (by simp)
  have hFun : ((fun s : ℝ=>oneParamActualGroupAdDot C (g (t+s))) ∘ (fun s : ℝ=>s-t)) =
      fun s=>oneParamActualGroupAdDot C (g s) := by
    funext s
    change oneParamActualGroupAdDot C (g (t+(s-t))) = oneParamActualGroupAdDot C (g s)
    rw [add_comm t (s-t),sub_add_cancel]
  simpa only [hFun,one_smul] using hD

/-- The actual two-variable line body constructed from the literal
increment supplies the adjoint ODE at any point in its true analytic
domain. The actual group representative and conjugation regularity
are explicit local hypotheses here; they follow near identity from
the earlier analytic family and actual source membership. -/
theorem oneParamActualGroupAd_line_body_derivative_dot (g : ℝ→ℝ→G) (p t : ℝ)
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g p t)) 0)
    (hc : ContinuousAt (g p) t)
    (hInc : AnalyticAt ℝ (oneParamLineIncrementDot C g) ((p,t),0)) :
    HasDerivAt (fun s : ℝ=>oneParamActualGroupAdDot C (g p s))
      ((oneParamActualGroupAdDot C (g p t)).comp
        (oneParamActualChartBracketDot C (oneParamLineBodyDot C g t p))) t := by
  have hL : AnalyticAt ℝ (fun s : ℝ=>((p,t),s)) 0 := analyticAt_const.prod analyticAt_id
  have hA : AnalyticAt ℝ (fun s : ℝ=>oneParamLineIncrementDot C g ((p,t),s)) 0 :=
    hInc.comp hL
  exact oneParamActualGroupAd_curve_derivative_dot C (g p) t
    (oneParamLineBodyDot C g t p) ha hc hA.differentiableAt.hasDerivAt

#check oneParamActualGroupConjugationDot
#print axioms oneParamActualGroupConjugationDot
#check oneParamActualGroupConjugation_zero_dot
#print axioms oneParamActualGroupConjugation_zero_dot
#check oneParamActualGroupConjugation_source_dot
#print axioms oneParamActualGroupConjugation_source_dot
#check oneParamActualGroupConjugation_mul_eventually_dot
#print axioms oneParamActualGroupConjugation_mul_eventually_dot
#check oneParamActualGroupAdDot
#print axioms oneParamActualGroupAdDot
#check oneParamActualGroupAd_one_dot
#print axioms oneParamActualGroupAd_one_dot
#check oneParamActualGroupConjugation_mul_hasFDerivAt_dot
#print axioms oneParamActualGroupConjugation_mul_hasFDerivAt_dot
#check oneParamActualGroupAd_mul_dot
#print axioms oneParamActualGroupAd_mul_dot
#check oneParamActualGroupAd_inv_left_dot
#print axioms oneParamActualGroupAd_inv_left_dot
#check oneParamActualGroupConjugation_near_chart_differentiable_dot
#print axioms oneParamActualGroupConjugation_near_chart_differentiable_dot
#check oneParamActualGroupAd_eq_chart_eventually_dot
#print axioms oneParamActualGroupAd_eq_chart_eventually_dot
#check oneParamActualGroupAd_along_increment_dot
#print axioms oneParamActualGroupAd_along_increment_dot
#check oneParamActualGroupAd_curve_derivative_dot
#print axioms oneParamActualGroupAd_curve_derivative_dot
#check oneParamActualGroupAd_line_body_derivative_dot
#print axioms oneParamActualGroupAd_line_body_derivative_dot

end Wigner.Supplement51.Parametric
