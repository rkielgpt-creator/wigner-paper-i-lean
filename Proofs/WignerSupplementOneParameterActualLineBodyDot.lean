module
public import WignerSupplementGeneralAnalyticGroupInterfaceDot
public import WignerSupplementOneParameterCompactWeightedCoverDot
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators

section Local
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → ℝ → G)

/-- The actual group-valued family is continuous at the base point
because its true chart coordinates are analytic and it really lies
in the source of the chart on a neighborhood. Analyticity of a
totalized chart alone would not suffice. -/
theorem oneParamLine_group_tendsto_dot (p : ℝ) (h₀ : g p 0 = 1)
    (ha : AnalyticAt ℝ (fun z : ℝ×ℝ => C.chart (g z.1 z.2)) (p,0))
    (hsource : ∀ᶠ z in 𝓝 (p,(0:ℝ)), g z.1 z.2 ∈ C.chart.source) :
    Tendsto (fun z : ℝ×ℝ => g z.1 z.2) (𝓝 (p,0)) (𝓝 (1:G)) := by
  let F : ℝ×ℝ → E := fun z => C.chart (g z.1 z.2)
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
def oneParamLineIncrementDot (z : (ℝ×ℝ)×ℝ) : E :=
  C.chart ((g z.1.1 z.1.2)⁻¹ * g z.1.1 (z.1.2+z.2))

/-- Actual local analyticity of the left increment for a family whose
base curve passes through identity. The inverse group element is put
back into the real chart only after proving its source membership. -/
theorem oneParamLine_increment_analytic_dot (p : ℝ) (h₀ : g p 0 = 1)
    (ha : AnalyticAt ℝ (fun z : ℝ×ℝ => C.chart (g z.1 z.2)) (p,0))
    (hsource : ∀ᶠ z in 𝓝 (p,(0:ℝ)), g z.1 z.2 ∈ C.chart.source) :
    AnalyticAt ℝ (oneParamLineIncrementDot C g) ((p,0),0) := by
  let X : Type := (ℝ×ℝ)×ℝ
  let x : X := ((p,0),0)
  let F : ℝ×ℝ → E := fun z => C.chart (g z.1 z.2)
  let L₀ : X →L[ℝ] (ℝ×ℝ) := ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ
  let L₁ : X →L[ℝ] (ℝ×ℝ) :=
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp L₀).prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp L₀)+ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ)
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
  have hA₀ : AnalyticAt ℝ (fun z : X => F (L₀ z)) x :=
    hF₀at.compContinuousLinearMap (u:=L₀)
  have hA₁ : AnalyticAt ℝ (fun z : X => F (L₁ z)) x :=
    hF₁at.compContinuousLinearMap (u:=L₁)
  have hIat : AnalyticAt ℝ I (F (L₀ x)) := by
    rw [hL₀,hF₀]
    exact C.inv_analytic
  have hAI : AnalyticAt ℝ (fun z : X => I (F (L₀ z))) x := hIat.comp (f := fun z : X => F (L₀ z)) (x := x) hA₀
  have hMat : AnalyticAt ℝ M (I (F (L₀ x)),F (L₁ x)) := by
    rw [hL₀,hL₁,hF₀,hI₀]
    exact C.mul_analytic
  have hAnal : AnalyticAt ℝ (fun z : X => M (I (F (L₀ z)),F (L₁ z))) x :=
    hMat.comp₂ hAI hA₁
  have ht₀ : Tendsto L₀ (𝓝 x) (𝓝 (p,0)) := by
    exact L₀.continuous.tendsto x
  have ht₁ : Tendsto L₁ (𝓝 x) (𝓝 (p,0)) := by
    simpa only [hL₁] using L₁.continuous.tendsto x
  have hG := oneParamLine_group_tendsto_dot C g p h₀ ha hsource
  have hGinv : Tendsto (fun z : ℝ×ℝ => (g z.1 z.2)⁻¹) (𝓝 (p,0)) (𝓝 (1:G)) := by
    simpa only [inv_one] using hG.inv
  have hInvSource : ∀ᶠ z in 𝓝 (p,(0:ℝ)), (g z.1 z.2)⁻¹ ∈ C.chart.source :=
    hGinv.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have he : (fun z : X => M (I (F (L₀ z)),F (L₁ z))) =ᶠ[𝓝 x]
      oneParamLineIncrementDot C g := by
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

/-- The actual left Maurer–Cartan body is the ordinary derivative at
zero of the literal group increment. Arguments are (time,parameter)
to match the degree-weighted analytic coefficient receiver. -/
def oneParamLineBodyDot (t p : ℝ) : E :=
  deriv (fun s : ℝ => oneParamLineIncrementDot C g ((p,t),s)) 0

/-- The actual body is jointly analytic near (0,p). The proof passes
through the true Fréchet derivative of the increment, and identifies
the fixed direction with the ordinary derivative on a neighborhood. -/
theorem oneParamLine_body_analytic_dot (p : ℝ) (h₀ : g p 0 = 1)
    (ha : AnalyticAt ℝ (fun z : ℝ×ℝ => C.chart (g z.1 z.2)) (p,0))
    (hsource : ∀ᶠ z in 𝓝 (p,(0:ℝ)), g z.1 z.2 ∈ C.chart.source) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => oneParamLineBodyDot C g z.1 z.2) (0,p) := by
  let H := oneParamLineIncrementDot C g
  let L : (ℝ×ℝ) →L[ℝ] ((ℝ×ℝ)×ℝ) :=
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod (ContinuousLinearMap.fst ℝ ℝ ℝ)).prod 0
  let u : (ℝ×ℝ)×ℝ := ((0:ℝ×ℝ),1)
  let ev : (((ℝ×ℝ)×ℝ) →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E u
  have hL : L (0,p) = ((p,0),0) := rfl
  have hH : AnalyticAt ℝ H ((p,0),0) := oneParamLine_increment_analytic_dot C g p h₀ ha hsource
  have hD : AnalyticAt ℝ (fderiv ℝ H) (L (0,p)) := by rw [hL]; exact hH.fderiv
  have hD' : AnalyticAt ℝ (fun z : ℝ×ℝ => fderiv ℝ H (L z)) (0,p) :=
    hD.compContinuousLinearMap (u:=L)
  have hAnal : AnalyticAt ℝ (fun z : ℝ×ℝ => ev (fderiv ℝ H (L z))) (0,p) :=
    (ev.analyticAt _).comp hD'
  have ht : Tendsto L (𝓝 (0,p)) (𝓝 ((p,0),0)) := by
    exact L.continuous.tendsto (0,p)
  have he : (fun z : ℝ×ℝ => ev (fderiv ℝ H (L z))) =ᶠ[𝓝 (0,p)]
      fun z => oneParamLineBodyDot C g z.1 z.2 := by
    filter_upwards [ht.eventually hH.eventually_analyticAt] with z hz
    let e : ℝ → (ℝ×ℝ)×ℝ := fun s => ((z.2,z.1),s)
    have hed : HasDerivAt e u 0 :=
      (hasDerivAt_const (0:ℝ) (z.2,z.1)).prodMk (hasDerivAt_id 0)
    have hFD : HasFDerivAt H (fderiv ℝ H (L z)) (L z) := hz.differentiableAt.hasFDerivAt
    have hder : HasDerivAt (H ∘ e) ((fderiv ℝ H (L z)) u) 0 :=
      hFD.comp_hasDerivAt_of_eq 0 hed (by rfl)
    exact hder.deriv.symm
  exact hAnal.congr he

end Local

section Family
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → ℝ → G)

def oneParamLineBodyCoordinateDot {m : ℕ} (B : E →L[ℝ] (Fin m→ℝ)) (t p : ℝ) : Fin m→ℝ :=
  B (oneParamLineBodyDot C g t p)

theorem oneParamLine_body_coordinate_analytic_dot {m : ℕ} (B : E →L[ℝ] (Fin m→ℝ))
    (K : Set ℝ) (hg : PaperAnalyticGroupFamilyDot C K g)
    (p : ℝ) (hp : p ∈ K) (k : Fin m) :
    AnalyticAt ℝ (fun z : ℝ×ℝ => oneParamLineBodyCoordinateDot C g B z.1 z.2 k) (0,p) := by
  let P : E →L[ℝ] ℝ := (ContinuousLinearMap.proj k).comp B
  exact (P.analyticAt _).comp
    (oneParamLine_body_analytic_dot C g p (hg.identity p hp) (hg.analytic p hp) (hg.chartLocal p hp))

/-- Actual compact one-real-parameter analytic line bodies have finite
original degree-weighted terms in a fixed coordinate system, with
true jointly analytic coefficients, exact common time radius and all
fixed-order derivative bounds. No uniform numerical rank premise. -/
theorem oneParamLine_body_compact_weighted_cover_dot {m : ℕ} (B : E →L[ℝ] (Fin m→ℝ))
    (K : Set ℝ) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ (A : ∀ p : K, OneParamWeightedChartDot (oneParamLineBodyCoordinateDot C g B) p.1)
      (S : Finset K) (r₀ : ℝ),
      0 < r₀ ∧ (∀ p ∈ S, r₀ ≤ (A p).radius/2) ∧
      (∀ u ∈ K, ∃ p ∈ S, |u-p.1| < (A p).radius/2 ∧
        ∀ t : ℝ, |t| ≤ r₀ → ∀ k : Fin m,
          oneParamLineBodyCoordinateDot C g B t u k =
            ∑ j : Finset.range ((A p).level+1), t^j.1*(A p).coeff j t (u-p.1)*
              ordinaryTaylorCoeffDot (fun x => oneParamLineBodyCoordinateDot C g B x u k) j.1) ∧
      ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧
        ∀ p ∈ S, ∀ j z, z ∈ Metric.closedBall (0:ℝ×ℝ) (A p).radius →
          ‖iteratedFDeriv ℝ n (fun q : ℝ×ℝ => (A p).coeff j q.1 q.2) z‖ ≤ M :=
  oneParamWeighted_compact_cover_dot (oneParamLineBodyCoordinateDot C g B) K hK
    (fun p hp k => oneParamLine_body_coordinate_analytic_dot C g B K hg p hp k)

end Family

#check oneParamLine_group_tendsto_dot
#print axioms oneParamLine_group_tendsto_dot
#check oneParamLineIncrementDot
#print axioms oneParamLineIncrementDot
#check oneParamLine_increment_analytic_dot
#print axioms oneParamLine_increment_analytic_dot
#check oneParamLineBodyDot
#print axioms oneParamLineBodyDot
#check oneParamLine_body_analytic_dot
#print axioms oneParamLine_body_analytic_dot
#check oneParamLineBodyCoordinateDot
#print axioms oneParamLineBodyCoordinateDot
#check oneParamLine_body_coordinate_analytic_dot
#print axioms oneParamLine_body_coordinate_analytic_dot
#check oneParamLine_body_compact_weighted_cover_dot
#print axioms oneParamLine_body_compact_weighted_cover_dot

end Wigner.Supplement51.Parametric
