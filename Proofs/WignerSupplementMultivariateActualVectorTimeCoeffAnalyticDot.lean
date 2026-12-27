module
public import WignerSupplementMultivariateActualParameterCoordinateExpansionDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology ContDiff Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The literal vector-valued ordinary time Taylor coefficient is an
analytic function of an arbitrary finite-dimensional parameter near every
actual joint analytic point. Use true coordinate extraction and the
verified linear-map Taylor composition theorem; not a separate assertion
of analyticity for the infinitely many coefficients. -/
theorem paperMultiActualParameterizedTimeCoeff_analyticAt_dot
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (F : X→ℝ→E) (p : X) (hF : AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0))
    (d : ℕ) : AnalyticAt ℝ (fun u => ordinaryTaylorCoeffDot (F u) d) p := by
  let eX : X ≃L[ℝ] (Fin (Module.finrank ℝ X)→ℝ) :=
    (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let eE : E ≃L[ℝ] (Fin (Module.finrank ℝ E)→ℝ) :=
    (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let g := paperMultiCoordinateJointFunctionDot eX eE p F
  have hg : AnalyticAt ℝ g 0 := paperMultiCoordinateJointFunction_analyticAt_dot eX eE p F hF
  have hG := paperMultiOriginalTimeTaylorCoeff_analytic_dot g hg d
  let c (u : X) := eX (u-p)
  have hZero : c p=0 := by simp [c]
  have hsub : AnalyticAt ℝ (fun u : X => u-p) p := analyticAt_id.sub analyticAt_const
  have hc : AnalyticAt ℝ c p := (eX.toContinuousLinearMap.analyticAt (p-p)).comp (f:=fun u : X => u-p) (x:=p) hsub
  have hG' : AnalyticAt ℝ (paperMultiOriginalTimeTaylorCoeffDot g d) (c p) := by
    rw [hZero]
    exact hG
  have h := (eE.symm.toContinuousLinearMap.analyticAt
    (paperMultiOriginalTimeTaylorCoeffDot g d (c p))).comp (f:=fun u => paperMultiOriginalTimeTaylorCoeffDot g d (c u)) (x:=p) (hG'.comp hc)
  apply h.congr
  have hP : Continuous (fun u : X => (u,(0:ℝ))) := continuous_id.prodMk continuous_const
  have htend : Tendsto (fun u : X => (u,(0:ℝ))) (𝓝 p) (𝓝 (p,0)) := hP.continuousAt
  have hA : ∀ᶠ u in 𝓝 p,AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (u,0) :=
    htend.eventually hF.eventually_analyticAt
  filter_upwards [hA] with u hu
  have hU : p+eX.symm (c u)=u := by
    change p+eX.symm (eX (u-p))=u
    rw [eX.symm_apply_apply,add_comm,sub_add_cancel]
  have hTime : AnalyticAt ℝ (F u) 0 :=
    hu.comp₂ (analyticAt_const : AnalyticAt ℝ (fun _ : ℝ => u) 0) analyticAt_id
  have hTime' : ContDiffAt ℝ ∞ (F (p+eX.symm (c u))) 0 := by
    rw [hU]
    exact hTime.contDiffAt
  have hCoeff := paperMultiCoordinateJointFunction_timeCoeff_dot eX eE p F (c u) d hTime'
  change eE.symm (paperMultiOriginalTimeTaylorCoeffDot g d (c u))=ordinaryTaylorCoeffDot (F u) d
  rw [hCoeff,hU,eE.symm_apply_apply]

#print axioms paperMultiActualParameterizedTimeCoeff_analyticAt_dot

end Wigner.SupplementPV.AnalyticGerms
