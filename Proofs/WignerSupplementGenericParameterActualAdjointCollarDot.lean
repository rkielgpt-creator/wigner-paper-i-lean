module
public import WignerSupplementOneParameterActualIndexedFrozenHeldFamilyDot
public import WignerSupplementGenericParameterActualLineBodyDot
public import WignerSupplementOneParameterActualCompactAdjointODEFrameDot

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology BigOperators

section ActualCollar
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [LocallyCompactSpace G] [T2Space G]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : X→ℝ→G)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- Pointwise frozen physical body is definitionally the
actual original body at the fixed original parameter. -/
theorem oneParamGenericLine_frozenBody_eq_dot (u : X) (t p : ℝ) :
    oneParamLineBodyDot C (oneParamFreezeActualFamilyDot g u) t p=
      oneParamGenericLineBodyDot C g t u :=
  rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
theorem oneParamGenericLine_frozenCoordinate_eq_dot {m : ℕ} (e : E→L[ℝ](Fin m→ℝ))
    (u : X) (t p : ℝ) :
    oneParamLineBodyCoordinateDot C (oneParamFreezeActualFamilyDot g u) e t p=
      oneParamGenericLineBodyCoordinateDot C g e t u :=
  rfl

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- Actual original increment analytic at a physical parameter
and time gives the true frozen dummy-parameter increment there,
by the fixed original-parameter affine pullback. -/
theorem oneParamGenericLine_frozenIncrement_analytic_dot (u : X) (t p : ℝ)
    (ha : AnalyticAt ℝ (oneParamGenericLineIncrementDot C g) ((u,t),0)) :
    AnalyticAt ℝ (oneParamLineIncrementDot C (oneParamFreezeActualFamilyDot g u)) ((p,t),0) := by
  let L : ((ℝ×ℝ)×ℝ)→((X×ℝ)×ℝ) := fun z=>((u,z.1.2),z.2)
  have hL : AnalyticAt ℝ L ((p,t),0) := by
    exact (analyticAt_const.prod
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ×ℝ) ℝ)).analyticAt _)).prod
        ((ContinuousLinearMap.snd ℝ (ℝ×ℝ) ℝ).analyticAt _)
  exact ha.comp (f := L) (x := ((p,t),0)) hL

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- All local regularity used by the true physical adjoint equation
holds on a *single* time collar of the actual compact parameter
family. In particular both the group value and its inverse lie in
the true chart source; the increment is actually jointly analytic
and conjugation is actually differentiable at identity. -/
theorem oneParamGenericLine_adjoint_regularity_collar_dot
    (K : Set X) (hK : IsCompact K) (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ R : ℝ, 0<R ∧ ∀ u∈K, ∀ t : ℝ, |t|≤R →
      g u t∈C.chart.source ∧ (g u t)⁻¹∈C.chart.source ∧
      AnalyticAt ℝ (fun z : X×ℝ=>C.chart (g z.1 z.2)) (u,t) ∧
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g u t)) 0 ∧
      DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((g u t)⁻¹)) 0 ∧
      AnalyticAt ℝ (oneParamGenericLineIncrementDot C g) ((u,t),0) := by
  let P (z : X×ℝ) : Prop :=
    g z.1 z.2∈C.chart.source ∧ (g z.1 z.2)⁻¹∈C.chart.source ∧
    AnalyticAt ℝ (fun w : X×ℝ=>C.chart (g w.1 w.2)) z ∧
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (g z.1 z.2)) 0 ∧
    DifferentiableAt ℝ (oneParamActualGroupConjugationDot C ((g z.1 z.2)⁻¹)) 0 ∧
    AnalyticAt ℝ (oneParamGenericLineIncrementDot C g) (z,0)
  apply Flandrin.Graph.compact_tube (p:=P) hK
  intro u hu
  have hG := oneParamGenericLine_group_tendsto_dot C g u (hg.identity u hu)
    (hg.analytic u hu) (hg.chartLocal u hu)
  have hGi : Tendsto (fun z : X×ℝ=>(g z.1 z.2)⁻¹) (𝓝 (u,0)) (𝓝 (1:G)) := by
    simpa only [inv_one] using hG.inv
  have hInvSource : ∀ᶠ z in 𝓝 (u,(0:ℝ)),(g z.1 z.2)⁻¹∈C.chart.source :=
    hGi.eventually (C.chart.open_source.mem_nhds C.one_mem)
  have hChartT : Tendsto C.chart (𝓝 (1:G)) (𝓝 (0:E)) := by
    simpa only [C.chart_one] using (C.chart.continuousAt C.one_mem).tendsto
  have hCoord : Tendsto (fun z : X×ℝ=>C.chart (g z.1 z.2)) (𝓝 (u,0)) (𝓝 (0:E)) :=
    hChartT.comp hG
  have hCoordInv : Tendsto (fun z : X×ℝ=>C.chart ((g z.1 z.2)⁻¹)) (𝓝 (u,0)) (𝓝 (0:E)) :=
    hChartT.comp hGi
  have hConj := oneParamActualGroupConjugation_near_chart_differentiable_dot C
  have hInc := oneParamGenericLine_increment_analytic_dot C g u (hg.identity u hu)
    (hg.analytic u hu) (hg.chartLocal u hu)
  have hInl : Tendsto (fun z : X×ℝ=>(z,(0:ℝ))) (𝓝 (u,0)) (𝓝 ((u,0),0)) :=
    (ContinuousLinearMap.inl ℝ (X×ℝ) ℝ).continuous.continuousAt.tendsto
  filter_upwards [hg.chartLocal u hu,hInvSource,(hg.analytic u hu).eventually_analyticAt,
    hCoord.eventually hConj,hCoordInv.eventually hConj,
    hInl.eventually hInc.eventually_analyticAt] with z hz hzi hzA hzD hziD hzInc
  change DifferentiableAt ℝ
    (oneParamActualGroupConjugationDot C (C.chart.symm (C.chart (g z.1 z.2)))) 0 at hzD
  change DifferentiableAt ℝ
    (oneParamActualGroupConjugationDot C (C.chart.symm (C.chart ((g z.1 z.2)⁻¹)))) 0 at hziD
  rw [C.chart.left_inv hz] at hzD
  rw [C.chart.left_inv hzi] at hziD
  exact ⟨hz,hzi,hzA,hzD,hziD,hzInc⟩

omit [FiniteDimensional ℝ X] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [T2Space G] in
/-- On the common true chart collar, the scaled physical adjoint
satisfies the exact normalized line-body ODE at every retained
parameter and scale. No differentiability of the group operation is
assumed outside the actual chart neighborhoods. -/
theorem oneParamGenericLine_adjoint_ODE_on_collar_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (K : Set X) (hK : IsCompact K)
    (hg : PaperAnalyticGroupFamilyDot C K g) :
    ∃ R : ℝ,0<R ∧ ∀ u∈K,∀ δ∈Icc (0:ℝ) 1,
      (oneParamActualCoordinateAdDot C e (g u (δ*0)) =
        ContinuousLinearMap.id ℝ (Fin m→ℝ)) ∧
      ∀ t : ℝ,|t|≤R →
        HasDerivAt (fun s : ℝ=>oneParamActualCoordinateAdDot C e (g u (δ*s)))
          ((oneParamActualCoordinateAdDot C e (g u (δ*t))).comp
            (oneParamActualChartCoordinateBracketDot C e
              (δ • oneParamGenericLineBodyCoordinateDot C g e.toContinuousLinearMap (δ*t) u))) t := by
  obtain ⟨R,hR,hReg⟩ := oneParamGenericLine_adjoint_regularity_collar_dot C g K hK hg
  refine ⟨R,hR,?_⟩
  intro u hu δ hδ
  refine ⟨?_,?_⟩
  · rw [mul_zero,hg.identity u hu,oneParamActualCoordinateAd_one_dot]
  · intro t ht
    have hδt : |δ*t|≤R := by
      rw [abs_mul,abs_of_nonneg hδ.1]
      exact (mul_le_of_le_one_left (abs_nonneg t) hδ.2).trans ht
    have h := hReg u hu (δ*t) hδt
    exact oneParamActualCoordinateAd_scaled_line_derivative_dot C e
      (oneParamFreezeActualFamilyDot g u) 0 δ t h.2.2.2.1 (hg.continuous u hu).continuousAt
      (oneParamGenericLine_frozenIncrement_analytic_dot C g u (δ*t) 0 h.2.2.2.2.2)

end ActualCollar

#check oneParamGenericLine_frozenBody_eq_dot
#print axioms oneParamGenericLine_frozenBody_eq_dot
#check oneParamGenericLine_frozenCoordinate_eq_dot
#print axioms oneParamGenericLine_frozenCoordinate_eq_dot
#check oneParamGenericLine_frozenIncrement_analytic_dot
#print axioms oneParamGenericLine_frozenIncrement_analytic_dot
#check oneParamGenericLine_adjoint_regularity_collar_dot
#print axioms oneParamGenericLine_adjoint_regularity_collar_dot
#check oneParamGenericLine_adjoint_ODE_on_collar_dot
#print axioms oneParamGenericLine_adjoint_ODE_on_collar_dot

end Wigner.Supplement51.Parametric
