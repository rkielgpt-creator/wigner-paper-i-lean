module
public import WignerSupplementActualIntrinsicLieAlgebraDot
public import WignerSupplementOneParameterActualGroupIncrementCalculusDot
public import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Actual intrinsic radial logarithmic derivatives and the
inverse-adjoint ODE for a genuine analytic curve through the
identity in a real local analytic group chart. The existing
one-real-parameter increment calculus is specialized to a
constant parameter family; no analytic matrix realization or
formal ODE hypothesis is introduced. Actual forward and
inverse adjoints multiply to identity on a genuine
neighborhood, so differentiating their actual product gives
the exact inverse-adjoint differential identity. -/
noncomputable section
namespace Wigner.Supplement51.Parametric
open Wigner.SupplementPV Filter Set
open scoped Topology ContDiff

variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- The literal intrinsic left body, specialized from the prior
real-parameter family to the actual fixed curve. -/
def intrinsicCurveLeftBodyDot (X : ℝ→G) (t : ℝ) : E :=
  oneParamLineBodyDot C (fun _ : ℝ=>X) t 0

theorem intrinsicCurveLeftBody_actual_dot (X : ℝ→G) (t : ℝ) :
    intrinsicCurveLeftBodyDot C X t=
      deriv (fun s : ℝ=>C.chart ((X t)⁻¹*X (t+s))) 0 := rfl

def intrinsicCurveRadialBodyDot (X : ℝ→G) (t : ℝ) : E :=
  t • intrinsicCurveLeftBodyDot C X t

def intrinsicCurveForwardAdjointDot (X : ℝ→G) (t : ℝ) : E→L[ℝ] E :=
  oneParamActualGroupAdDot C (X t)

def intrinsicCurveInverseAdjointDot (X : ℝ→G) (t : ℝ) : E→L[ℝ] E :=
  oneParamActualGroupAdDot C (X t)⁻¹

/-- The constant parameter family inherits actual local source
membership from the genuine continuous curve through identity. -/
theorem intrinsicCurve_constant_family_inputs_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    AnalyticAt ℝ (fun z : ℝ×ℝ=>C.chart (X z.2)) (0:ℝ×ℝ) ∧
      ∀ᶠ z : ℝ×ℝ in 𝓝 (0:ℝ×ℝ),X z.2∈C.chart.source := by
  have hAt : X 0∈C.chart.source := by rw [hX.identity]; exact C.one_mem
  have hC : ContinuousAt (fun z : ℝ×ℝ=>X z.2) (0:ℝ×ℝ) :=
    (hX.continuous.comp continuous_snd).continuousAt
  exact ⟨hX.analytic.comp (f:=fun z : ℝ×ℝ => z.2) (x:=0) analyticAt_snd,hC.eventually (C.chart.open_source.mem_nhds hAt)⟩

theorem intrinsicCurve_increment_analytic_near_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      AnalyticAt ℝ (oneParamLineIncrementDot C (fun _ : ℝ=>X)) (((0:ℝ),t),0) := by
  obtain ⟨ha,hs⟩ := intrinsicCurve_constant_family_inputs_dot C X hX
  have hInc := oneParamLine_increment_analytic_dot C (fun _ : ℝ=>X) 0 hX.identity ha hs
  have hC : Continuous (fun t : ℝ=>(((0:ℝ),t),(0:ℝ))) :=
    (continuous_const.prodMk continuous_id).prodMk continuous_const
  have hT : Tendsto (fun t : ℝ=>(((0:ℝ),t),(0:ℝ))) (𝓝 (0:ℝ))
      (𝓝 (((0:ℝ),(0:ℝ)),(0:ℝ))) := hC.continuousAt.tendsto
  exact hT.eventually hInc.eventually_analyticAt

theorem intrinsicCurve_leftBody_analytic_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    AnalyticAt ℝ (intrinsicCurveLeftBodyDot C X) (0:ℝ) := by
  obtain ⟨ha,hs⟩ := intrinsicCurve_constant_family_inputs_dot C X hX
  have hBody := oneParamLine_body_analytic_dot C (fun _ : ℝ=>X) 0 hX.identity ha hs
  exact hBody.compContinuousLinearMap (u:=ContinuousLinearMap.inl ℝ ℝ ℝ)

theorem intrinsicCurve_radialBody_analytic_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    AnalyticAt ℝ (intrinsicCurveRadialBodyDot C X) (0:ℝ) :=
  (analyticAt_id : AnalyticAt ℝ (id:ℝ→ℝ) 0).smul (intrinsicCurve_leftBody_analytic_dot C X hX)

/-- Literal radial increment with parameter t(1+s). The scale
factor t is included once in the actual derivative. -/
theorem intrinsicCurve_radialIncrement_near_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      HasDerivAt (fun s : ℝ=>C.chart ((X t)⁻¹*X (t*(1+s))))
        (intrinsicCurveRadialBodyDot C X t) 0 := by
  filter_upwards [intrinsicCurve_increment_analytic_near_dot C X hX] with t ht
  have hInc : AnalyticAt ℝ (oneParamLineIncrementDot C (fun _ : ℝ=>X))
      (((0:ℝ),t*1),0) := by simpa only [mul_one] using ht
  have h := oneParamActualScaledLine_leftIncrement_hasDerivAt_dot C (fun _ : ℝ=>X) 0 t 1 hInc
  simpa only [mul_one,intrinsicCurveRadialBodyDot,intrinsicCurveLeftBodyDot] using h

/-- Actual adjoint field of an actual analytic group expression.
Its chart expression is used only on the genuine local source,
where the true group Ad agrees with the actual chart Ad. -/
theorem intrinsicActualAd_expr_analytic_dot (Z : ℝ→G)
    (hZ : OneParamChartAnalyticExprDot C Z (0:ℝ)) :
    AnalyticAt ℝ (fun t=>oneParamActualGroupAdDot C (Z t)) (0:ℝ) := by
  let z := fun t=>C.chart (Z t)
  have hz₀ : z 0=0 := by simp [z,hZ.identity,C.chart_one]
  have hAd : AnalyticAt ℝ (oneParamActualChartAdDot C) (z 0) := by
    rw [hz₀]
    exact oneParamActualChartAd_analytic_dot C
  have hA : AnalyticAt ℝ (fun t=>oneParamActualChartAdDot C (z t)) 0 :=
    hAd.comp hZ.analytic
  have hz : AnalyticAt ℝ z 0 := hZ.analytic
  have hT : Tendsto z (𝓝 (0:ℝ)) (𝓝 (0:E)) := by
    simpa only [hz₀] using hz.continuousAt.tendsto
  apply hA.congr
  filter_upwards [(oneParamActualGroupAd_eq_chart_eventually_dot C).comp_tendsto hT,
    oneParamChartExpr_source_dot C hZ] with t he hs
  change oneParamActualGroupAdDot C (C.chart.symm (C.chart (Z t)))=
    oneParamActualChartAdDot C (C.chart (Z t)) at he
  rw [C.chart.left_inv hs] at he
  exact he.symm

theorem intrinsicCurve_adjoint_analytic_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    AnalyticAt ℝ (intrinsicCurveForwardAdjointDot C X) (0:ℝ) ∧
    AnalyticAt ℝ (intrinsicCurveInverseAdjointDot C X) (0:ℝ) := by
  have hExpr : OneParamChartAnalyticExprDot C X (0:ℝ) :=
    ⟨hX.identity,hX.continuous.continuousAt,hX.analytic⟩
  exact ⟨intrinsicActualAd_expr_analytic_dot C X hExpr,
    intrinsicActualAd_expr_analytic_dot C (fun t=>(X t)⁻¹) (oneParamChartExpr_inv_dot C hExpr)⟩

/-- The actual two conjugation maps are differentiable at the
identity chart argument, for the actual nearby curve values
and their genuine inverses. -/
theorem intrinsicCurve_conjugation_near_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (X t)) 0 ∧
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (X t)⁻¹) 0 := by
  have hT : Tendsto X (𝓝 (0:ℝ)) (𝓝 (1:G)) := by
    simpa only [hX.identity] using (hX.continuous.continuousAt (x:=0)).tendsto
  have hiT : Tendsto (fun t=>(X t)⁻¹) (𝓝 (0:ℝ)) (𝓝 (1:G)) := by
    simpa only [inv_one] using hT.inv
  have hNear := oneParamActualGroupConjugation_near_one_differentiable_dot C
  exact (hT.eventually hNear).and (hiT.eventually hNear)

/-- The true inverse adjoint ODE, as an actual germ at zero.
The forward Ad equation is the actual intrinsic group
increment theorem. Actual forward and inverse Ad multiply
to identity on a neighborhood; differentiating that genuine
identity gives the inverse equation. The radial multiplier
is t and the sign and order are exactly -ad(L) A. -/
theorem intrinsicCurve_inverseAdjoint_radialODE_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    (fun t=>t • deriv (intrinsicCurveInverseAdjointDot C X) t) =ᶠ[𝓝 (0:ℝ)]
      (fun t=> -(oneParamActualChartBracketDot C (intrinsicCurveRadialBodyDot C X t) *
        intrinsicCurveInverseAdjointDot C X t)) := by
  let F := intrinsicCurveForwardAdjointDot C X
  let A := intrinsicCurveInverseAdjointDot C X
  let B := oneParamActualChartBracketDot C
  have hA : AnalyticAt ℝ A (0:ℝ) := (intrinsicCurve_adjoint_analytic_dot C X hX).2
  have hConj := intrinsicCurve_conjugation_near_dot C X hX
  have hAF : (fun t=>A t*F t) =ᶠ[𝓝 (0:ℝ)] (fun _=>1) := by
    filter_upwards [hConj] with t ht
    simpa only [A,F,intrinsicCurveInverseAdjointDot,intrinsicCurveForwardAdjointDot,
      ContinuousLinearMap.mul_def] using! oneParamActualGroupAd_inv_left_dot C ht.1 ht.2
  have hFA : (fun t=>F t*A t) =ᶠ[𝓝 (0:ℝ)] (fun _=>1) := by
    filter_upwards [hConj] with t ht
    have hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((X t)⁻¹)⁻¹) 0 := by
      simpa only [inv_inv] using ht.1
    have h := oneParamActualGroupAd_inv_left_dot C ht.2 hi
    simpa only [inv_inv,F,A,intrinsicCurveForwardAdjointDot,intrinsicCurveInverseAdjointDot,
      ContinuousLinearMap.mul_def] using! h
  filter_upwards [hA.eventually_analyticAt,intrinsicCurve_increment_analytic_near_dot C X hX,
    hConj,hAF.eventuallyEq_nhds,hAF,hFA] with t htA htInc htConj htGerm htAF htFA
  let d := B (intrinsicCurveLeftBodyDot C X t)
  have hDF : HasDerivAt F (F t*d) t := by
    simpa only [F,d,B,intrinsicCurveForwardAdjointDot,intrinsicCurveLeftBodyDot,
      ContinuousLinearMap.mul_def] using!
      oneParamActualGroupAd_line_body_derivative_dot C (fun _ : ℝ=>X) 0 t
        htConj.1 hX.continuous.continuousAt htInc
  have hDA : HasDerivAt A (deriv A t) t := htA.differentiableAt.hasDerivAt
  have hConst : HasDerivAt (fun s=>A s*F s) 0 t :=
    (hasDerivAt_const t (1:E→L[ℝ]E)).congr_of_eventuallyEq htGerm
  have h := (hDA.mul hDF).unique hConst
  have he : deriv A t*F t+d=0 := by
    simpa only [←mul_assoc,htAF,one_mul] using h
  have hNeg : deriv A t*F t= -d := by
    have hh : deriv A t*F t=0-d := eq_sub_iff_add_eq.mpr he
    simpa only [zero_sub] using hh
  have hDA' : deriv A t= -(d*A t) := by
    calc
      _=(deriv A t*F t)*A t := by rw [mul_assoc,htFA,mul_one]
      _=_ := by rw [hNeg,neg_mul]
  change t • deriv A t = -(B (t • intrinsicCurveLeftBodyDot C X t)*A t)
  rw [hDA',map_smul,smul_mul_assoc,smul_neg]

/-- No ODE, normalization, or group analytic field premise is
left beyond the actual analytic curve through identity. -/
structure IntrinsicCurveRadialAdjointDataDot (X : ℝ→G) : Prop where
  radialAnalytic : AnalyticAt ℝ (intrinsicCurveRadialBodyDot C X) 0
  inverseAdjointAnalytic : AnalyticAt ℝ (intrinsicCurveInverseAdjointDot C X) 0
  radialZero : intrinsicCurveRadialBodyDot C X 0=0
  inverseAdjointOne : intrinsicCurveInverseAdjointDot C X 0=ContinuousLinearMap.id ℝ E
  radialODE : (fun t=>t • deriv (intrinsicCurveInverseAdjointDot C X) t) =ᶠ[𝓝 (0:ℝ)]
    (fun t=> -(oneParamActualChartBracketDot C (intrinsicCurveRadialBodyDot C X t) *
      intrinsicCurveInverseAdjointDot C X t))
  actualRadialIncrement : ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
    HasDerivAt (fun s : ℝ=>C.chart ((X t)⁻¹*X (t*(1+s)))) (intrinsicCurveRadialBodyDot C X t) 0
  actualConjugationInverse : ∀ᶠ t : ℝ in 𝓝 (0:ℝ),
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (X t)⁻¹) 0

theorem intrinsicCurve_radialAdjointData_dot (X : ℝ→G)
    (hX : PaperAnalyticGroupCurveDot C X) :
    IntrinsicCurveRadialAdjointDataDot C X := by
  refine ⟨intrinsicCurve_radialBody_analytic_dot C X hX,
    (intrinsicCurve_adjoint_analytic_dot C X hX).2,?_,?_,
    intrinsicCurve_inverseAdjoint_radialODE_dot C X hX,
    intrinsicCurve_radialIncrement_near_dot C X hX,
    (intrinsicCurve_conjugation_near_dot C X hX).mono fun _ ht=>ht.2⟩
  · simp only [intrinsicCurveRadialBodyDot,zero_smul]
  · rw [intrinsicCurveInverseAdjointDot,hX.identity,inv_one,oneParamActualGroupAd_one_dot C]

#print axioms intrinsicCurveLeftBody_actual_dot
#print axioms intrinsicCurve_constant_family_inputs_dot
#print axioms intrinsicCurve_increment_analytic_near_dot
#print axioms intrinsicCurve_leftBody_analytic_dot
#print axioms intrinsicCurve_radialBody_analytic_dot
#print axioms intrinsicCurve_radialIncrement_near_dot
#print axioms intrinsicActualAd_expr_analytic_dot
#print axioms intrinsicCurve_adjoint_analytic_dot
#print axioms intrinsicCurve_conjugation_near_dot
#print axioms intrinsicCurve_inverseAdjoint_radialODE_dot
#print axioms intrinsicCurve_radialAdjointData_dot

end Wigner.Supplement51.Parametric
