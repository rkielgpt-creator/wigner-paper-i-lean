module
public import WignerSupplementMultivariateActualLineScaledAnalyticBodyDot
public import WignerSupplementMultivariateCompactParameterGeometricCoefficientsDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Literal compact physical parameter/scale/time collar. The scale
interval is [0,1] and its zero endpoint is included. -/
def paperMultiLinePhysicalCollarDot {B : E→L[ℝ] E→L[ℝ] E} {F : X→ℝ→E} {p : X}
    (D : PaperMultiLineLocalAnalyticDataDot B F p) : Set ((X×ℝ)×ℝ) :=
  (Metric.closedBall p D.radius ×ˢ Set.Icc (0:ℝ) 1) ×ˢ Metric.closedBall (0:ℝ) D.radius

theorem paperMultiLinePhysicalCollar_compact_dot [FiniteDimensional ℝ X]
    {B : E→L[ℝ] E→L[ℝ] E} {F : X→ℝ→E} {p : X}
    (D : PaperMultiLineLocalAnalyticDataDot B F p) :
    IsCompact (paperMultiLinePhysicalCollarDot D) :=
  ((isCompact_closedBall p D.radius).prod isCompact_Icc).prod (isCompact_closedBall 0 D.radius)

/-- The actual normalized scalar body coefficients have one common
geometric bound on true ordinary time coefficients, on the entire
closed physical collar (all selected words, parameters, scale and
actual time centers, every derivative order). This consumes the true
compact analytic directional theorem, not an asserted uniform analytic
radius or a moving-frame derivative. -/
theorem paperMultiLineBodyScalarCoeff_uniform_geometric_dot [FiniteDimensional ℝ X]
    {B : E→L[ℝ] E→L[ℝ] E} {F : X→ℝ→E} {p : X}
    (D : PaperMultiLineLocalAnalyticDataDot B F p) :
    ∃ M K : ℝ,0≤M ∧ 1≤K ∧ ∀ w : PaperMultiLineSelectedWordDot D,
      ∀ q∈paperMultiLinePhysicalCollarDot D,∀ n : ℕ,
        ‖ordinaryTaylorCoeffDot (fun t : ℝ => paperMultiLineBodyScalarCoeffDot D w (q.1,q.2+t)) n‖≤M*K^n := by
  classical
  let C : Finset (PaperMultiLineSelectedWordDot D) := Finset.univ
  let S (_ : PaperMultiLineSelectedWordDot D) := paperMultiLinePhysicalCollarDot D
  let L (w : PaperMultiLineSelectedWordDot D) : List ((((X×ℝ)×ℝ)→ℝ)×Unit) :=
    [(paperMultiLineBodyScalarCoeffDot D w,())]
  have hS : ∀ w∈C,IsCompact (S w) := fun _ _ => paperMultiLinePhysicalCollar_compact_dot D
  have hA : ∀ w∈C,∀ a∈L w,AnalyticOnNhd ℝ a.1 (S w) := by
    intro w hw a ha q hq
    obtain rfl := List.mem_singleton.mp ha
    have hq' : (q.1.1∈Metric.closedBall p D.radius ∧ q.1.2∈Set.Icc (0:ℝ) 1) ∧
        q.2∈Metric.closedBall (0:ℝ) D.radius := hq
    exact paperMultiLineBodyScalarCoeff_analyticAt_dot D w q hq'.1.1 hq'.1.2 hq'.2
  obtain ⟨M,K,hM,hK,hBound⟩ :=
    paperMultiFiniteCompactAnalyticCoefficients_time_geometric_dot C S L hS hA
  refine ⟨M,K,hM,hK,?_⟩
  intro w q hq n
  exact hBound w (Finset.mem_univ w) (paperMultiLineBodyScalarCoeffDot D w,())
    (List.mem_singleton.mpr rfl) q hq n

/-- Uniform actual bracket coefficient magnitude over all selected
triples and all points of the true closed local parameter collar.
Use the already proven compact analytic coefficient bound at ordinary
Taylor order zero. No uniform rank condition. -/
theorem paperMultiLineBracketCoeff_uniform_bound_dot [FiniteDimensional ℝ X]
    {B : E→L[ℝ] E→L[ℝ] E} {F : X→ℝ→E} {p : X}
    (D : PaperMultiLineLocalAnalyticDataDot B F p) :
    ∃ C : ℝ,0≤C ∧ ∀ i j k : PaperMultiLineSelectedWordDot D,
      ∀ u∈Metric.closedBall p D.radius,|paperMultiLineBracketCoeffDot D i j k u|≤C := by
  classical
  let A := (PaperMultiLineSelectedWordDot D)×(PaperMultiLineSelectedWordDot D)×
    (PaperMultiLineSelectedWordDot D)
  let C : Finset A := Finset.univ
  let S (_ : A) := Metric.closedBall p D.radius ×ˢ ({0}:Set ℝ)
  let a (i : A) (q : X×ℝ) := paperMultiLineBracketCoeffDot D i.1 i.2.1 i.2.2 q.1
  let L (i : A) : List (((X×ℝ)→ℝ)×Unit) := [(a i,())]
  have hS : ∀ i∈C,IsCompact (S i) := fun _ _ => (isCompact_closedBall p D.radius).prod isCompact_singleton
  have hA : ∀ i∈C,∀ b∈L i,AnalyticOnNhd ℝ b.1 (S i) := by
    intro i hi b hb q hq
    obtain rfl := List.mem_singleton.mp hb
    have hq' : q.1∈Metric.closedBall p D.radius := hq.1
    exact (paperMultiLineBracketCoeff_analyticAt_dot D i.1 i.2.1 i.2.2 q.1 hq').comp
      ((ContinuousLinearMap.fst ℝ X ℝ).analyticAt q)
  obtain ⟨M,K,hM,_,hBound⟩ :=
    paperMultiFiniteCompactAnalyticCoefficients_time_geometric_dot C S L hS hA
  refine ⟨M,hM,?_⟩
  intro i j k u hu
  let idx : A := (i,j,k)
  have hq : (u,(0:ℝ))∈S idx := ⟨hu,rfl⟩
  have h := hBound idx (Finset.mem_univ idx) (a idx,()) (List.mem_singleton.mpr rfl) (u,0) hq 0
  simpa only [ordinaryTaylorCoeff_zero_dot,zero_add,pow_zero,mul_one,Real.norm_eq_abs,a,idx] using h

#print axioms paperMultiLinePhysicalCollar_compact_dot
#print axioms paperMultiLineBodyScalarCoeff_uniform_geometric_dot
#print axioms paperMultiLineBracketCoeff_uniform_bound_dot

end Wigner.SupplementPV.AnalyticGerms
