module
public import WignerSupplementOneParameterActualLineBodyDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators

section GenericX
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

omit [FiniteDimensional ℝ X] in
/-- Actual group-valued arbitrary finite-dimensional parameter
family at its identity base point. This is the exact local-chart
proof used in the real-parameter version, with only the
parameter coordinate type generalized. -/
theorem oneParamGenericLine_group_tendsto_dot (p : X) (h₀ : g p 0 = 1)
    (ha : AnalyticAt ℝ (fun z : X×ℝ => C.chart (g z.1 z.2)) (p,0))
    (hsource : ∀ᶠ z in 𝓝 (p,(0:ℝ)), g z.1 z.2 ∈ C.chart.source) :
    Tendsto (fun z : X×ℝ => g z.1 z.2) (𝓝 (p,0)) (𝓝 (1:G)) := by
  let F : X×ℝ → E := fun z => C.chart (g z.1 z.2)
  have hF₀ : F (p,0) = 0 := by simp [F,h₀,C.chart_one]
  have htar : (0:E) ∈ C.chart.target := by
    rw [← C.chart_one]
    exact C.chart.map_source C.one_mem
  have hInv : C.chart.symm (0:E) = 1 := by
    rw [← C.chart_one,C.chart.left_inv C.one_mem]
  have hFa : AnalyticAt ℝ F (p,0) := ha
  have ht := hFa.continuousAt.tendsto
  rw [hF₀] at ht
  have hComp := (C.chart.continuousAt_symm htar).tendsto.comp ht
  rw [hInv] at hComp
  apply hComp.congr'
  filter_upwards [hsource] with z hz
  change C.chart.symm (C.chart (g z.1 z.2)) = g z.1 z.2
  exact C.chart.left_inv hz

/-- The literal left-translated increment, ordered as (parameter,time,
increment). No formal Taylor curve is substituted for the actual group. -/
def oneParamGenericLineIncrementDot (z : (X×ℝ)×ℝ) : E :=
  C.chart ((g z.1.1 z.1.2)⁻¹ * g z.1.1 (z.1.2+z.2))

omit [FiniteDimensional ℝ X] in
/-- Actual local analyticity of the left increment for a family whose
base curve passes through identity. The inverse group element is put
back into the real chart only after proving its source membership. -/
theorem oneParamGenericLine_increment_analytic_dot (p : X) (h₀ : g p 0 = 1)
    (ha : AnalyticAt ℝ (fun z : X×ℝ => C.chart (g z.1 z.2)) (p,0))
    (hsource : ∀ᶠ z in 𝓝 (p,(0:ℝ)), g z.1 z.2 ∈ C.chart.source) :
    AnalyticAt ℝ (oneParamGenericLineIncrementDot C g) ((p,0),0) := by
  let Z := (X×ℝ)×ℝ
  let x : Z := ((p,0),0)
  let F : X×ℝ → E := fun z => C.chart (g z.1 z.2)
  let L₀ : Z →L[ℝ] (X×ℝ) := ContinuousLinearMap.fst ℝ (X×ℝ) ℝ
  let L₁ : Z →L[ℝ] (X×ℝ) :=
    ((ContinuousLinearMap.fst ℝ X ℝ).comp L₀).prod
      (((ContinuousLinearMap.snd ℝ X ℝ).comp L₀)+ContinuousLinearMap.snd ℝ (X×ℝ) ℝ)
  let I : E → E := fun y => C.chart ((C.chart.symm y)⁻¹)
  let M : E×E → E := fun y => C.chart (C.chart.symm y.1*C.chart.symm y.2)
  have hF₀ : F (p,0) = 0 := by simp [F,h₀,C.chart_one]
  have hL₀ : L₀ x = (p,0) := rfl
  have hL₁ : L₁ x = (p,0) := by change (p,(0:ℝ)+0) = _; simp
  have hInv : C.chart.symm (0:E) = 1 := by rw [← C.chart_one,C.chart.left_inv C.one_mem]
  have hI₀ : I 0 = 0 := by
    change C.chart ((C.chart.symm (0:E))⁻¹) = 0
    rw [hInv,inv_one,C.chart_one]
  have hF₀at : AnalyticAt ℝ F (L₀ x) := by rw [hL₀]; exact ha
  have hF₁at : AnalyticAt ℝ F (L₁ x) := by rw [hL₁]; exact ha
  have hA₀ : AnalyticAt ℝ (fun z : Z => F (L₀ z)) x :=
    hF₀at.compContinuousLinearMap (u:=L₀)
  have hA₁ : AnalyticAt ℝ (fun z : Z => F (L₁ z)) x :=
    hF₁at.compContinuousLinearMap (u:=L₁)
  have hIat : AnalyticAt ℝ I (F (L₀ x)) := by
    rw [hL₀,hF₀]
    exact C.inv_analytic
  have hAI : AnalyticAt ℝ (fun z : Z => I (F (L₀ z))) x := hIat.comp (f := fun z : Z => F (L₀ z)) (x := x) hA₀
  have hMat : AnalyticAt ℝ M (I (F (L₀ x)),F (L₁ x)) := by
    rw [hL₀,hL₁,hF₀,hI₀]
    exact C.mul_analytic
  have hAnal : AnalyticAt ℝ (fun z : Z => M (I (F (L₀ z)),F (L₁ z))) x :=
    hMat.comp₂ hAI hA₁
  have ht₀ : Tendsto L₀ (𝓝 x) (𝓝 (p,0)) := by
    exact L₀.continuous.tendsto x
  have ht₁ : Tendsto L₁ (𝓝 x) (𝓝 (p,0)) := by
    simpa only [hL₁] using L₁.continuous.tendsto x
  have hG := oneParamGenericLine_group_tendsto_dot C g p h₀ ha hsource
  have hGinv : Tendsto (fun z : X×ℝ => (g z.1 z.2)⁻¹) (𝓝 (p,0)) (𝓝 (1:G)) := by
    simpa only [inv_one] using hG.inv
  have hInvSource : ∀ᶠ z in 𝓝 (p,(0:ℝ)), (g z.1 z.2)⁻¹ ∈ C.chart.source :=
    hGinv.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have he : (fun z : Z => M (I (F (L₀ z)),F (L₁ z))) =ᶠ[𝓝 x]
      oneParamGenericLineIncrementDot C g := by
    filter_upwards [ht₀.eventually hsource,ht₁.eventually hsource,
      ht₀.eventually hInvSource] with z hz₀ hz₁ hzi
    change g z.1.1 z.1.2 ∈ C.chart.source at hz₀
    change g z.1.1 (z.1.2+z.2) ∈ C.chart.source at hz₁
    change (g z.1.1 z.1.2)⁻¹ ∈ C.chart.source at hzi
    change C.chart (C.chart.symm (C.chart ((C.chart.symm (C.chart (g z.1.1 z.1.2)))⁻¹)) *
      C.chart.symm (C.chart (g z.1.1 (z.1.2+z.2)))) =
      C.chart ((g z.1.1 z.1.2)⁻¹*g z.1.1 (z.1.2+z.2))
    rw [C.chart.left_inv hz₀,C.chart.left_inv hzi,C.chart.left_inv hz₁]
  exact hAnal.congr he


def oneParamGenericLineBodyDot (t : ℝ) (p : X) : E :=
  deriv (fun s : ℝ => oneParamGenericLineIncrementDot C g ((p,t),s)) 0

omit [FiniteDimensional ℝ X] in
/-- The actual body is jointly analytic near (0,p). The proof passes
through the true Fréchet derivative of the increment, and identifies
the fixed direction with the ordinary derivative on a neighborhood. -/
theorem oneParamGenericLine_body_analytic_dot (p : X) (h₀ : g p 0 = 1)
    (ha : AnalyticAt ℝ (fun z : X×ℝ => C.chart (g z.1 z.2)) (p,0))
    (hsource : ∀ᶠ z in 𝓝 (p,(0:ℝ)), g z.1 z.2 ∈ C.chart.source) :
    AnalyticAt ℝ (fun z : ℝ×X => oneParamGenericLineBodyDot C g z.1 z.2) (0,p) := by
  let H := oneParamGenericLineIncrementDot C g
  let L : (ℝ×X) →L[ℝ] ((X×ℝ)×ℝ) :=
    ((ContinuousLinearMap.snd ℝ ℝ X).prod (ContinuousLinearMap.fst ℝ ℝ X)).prod 0
  let u : (X×ℝ)×ℝ := ((0:X×ℝ),1)
  let ev : (((X×ℝ)×ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E u
  have hL : L (0,p) = ((p,0),0) := rfl
  have hH : AnalyticAt ℝ H ((p,0),0) := oneParamGenericLine_increment_analytic_dot C g p h₀ ha hsource
  have hD : AnalyticAt ℝ (fderiv ℝ H) (L (0,p)) := by rw [hL]; exact hH.fderiv
  have hD' : AnalyticAt ℝ (fun z : ℝ×X => fderiv ℝ H (L z)) (0,p) :=
    hD.compContinuousLinearMap (u:=L)
  have hAnal : AnalyticAt ℝ (fun z : ℝ×X => ev (fderiv ℝ H (L z))) (0,p) :=
    (ev.analyticAt _).comp hD'
  have ht : Tendsto L (𝓝 (0,p)) (𝓝 ((p,0),0)) := by
    exact L.continuous.tendsto (0,p)
  have he : (fun z : ℝ×X => ev (fderiv ℝ H (L z))) =ᶠ[𝓝 (0,p)]
      fun z => oneParamGenericLineBodyDot C g z.1 z.2 := by
    filter_upwards [ht.eventually hH.eventually_analyticAt] with z hz
    let e : ℝ → (X×ℝ)×ℝ := fun s => ((z.2,z.1),s)
    have hed : HasDerivAt e u 0 :=
      (hasDerivAt_const (0:ℝ) (z.2,z.1)).prodMk (hasDerivAt_id 0)
    have hFD : HasFDerivAt H (fderiv ℝ H (L z)) (L z) := hz.differentiableAt.hasFDerivAt
    have hder : HasDerivAt (H ∘ e) ((fderiv ℝ H (L z)) u) 0 :=
      hFD.comp_hasDerivAt_of_eq 0 hed (by rfl)
    exact hder.deriv.symm
  exact hAnal.congr he


def oneParamGenericLineBodyCoordinateDot {m : ℕ} (e : E→L[ℝ](Fin m→ℝ)) (t : ℝ) (u : X) : Fin m→ℝ :=
  e (oneParamGenericLineBodyDot C g t u)

omit [FiniteDimensional ℝ X] in
theorem oneParamGenericLine_body_coordinate_analytic_dot {m : ℕ} (e : E→L[ℝ](Fin m→ℝ))
    (K : Set X) (hg : PaperAnalyticGroupFamilyDot C K g) (u : X) (hu : u∈K) (k : Fin m) :
    AnalyticAt ℝ (fun z : ℝ×X=>oneParamGenericLineBodyCoordinateDot C g e z.1 z.2 k) (0,u) := by
  let P : E→L[ℝ]ℝ := (ContinuousLinearMap.proj k).comp e
  exact (P.analyticAt _).comp
    (oneParamGenericLine_body_analytic_dot C g u (hg.identity u hu) (hg.analytic u hu) (hg.chartLocal u hu))


end GenericX

#check oneParamGenericLine_group_tendsto_dot
#print axioms oneParamGenericLine_group_tendsto_dot
#check oneParamGenericLineIncrementDot
#print axioms oneParamGenericLineIncrementDot
#check oneParamGenericLine_increment_analytic_dot
#print axioms oneParamGenericLine_increment_analytic_dot
#check oneParamGenericLineBodyDot
#print axioms oneParamGenericLineBodyDot
#check oneParamGenericLine_body_analytic_dot
#print axioms oneParamGenericLine_body_analytic_dot
#check oneParamGenericLineBodyCoordinateDot
#print axioms oneParamGenericLineBodyCoordinateDot
#check oneParamGenericLine_body_coordinate_analytic_dot
#print axioms oneParamGenericLine_body_coordinate_analytic_dot
end Wigner.Supplement51.Parametric
