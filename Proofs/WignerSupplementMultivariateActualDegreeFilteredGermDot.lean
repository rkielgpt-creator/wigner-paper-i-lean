module
public import WignerSupplementMultivariateActualCompactParameterExpansionDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter
open scoped Topology BigOperators Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A single finite set of original analytic vector functions, selected
before any requested degree. Every original function has an actual local
analytic representation using only coordinatewise lower-degree members.
The analytic neighborhoods may initially depend on the requested vector. -/
structure PaperMultiDegreeFilteredAnalyticGermDot {I : Type*} {s : ℕ}
    (d : I→PaperMultiExponentDot s) (f : I→X→E) (p : X) where
  selected : Finset I
  representation : I→List ((X→ℝ)×I)
  analyticDegree : ∀ i,∀ a∈representation i,
    AnalyticAt ℝ a.1 p ∧ a.2∈selected ∧ d a.2≤d i
  exactGerm : ∀ i,f i=ᶠ[𝓝 p] (fun u =>
    ((representation i).map (fun a => a.1 u • f a.2 u)).sum)

/-- Actual degree-filtered finite original analytic generation in
arbitrary finite-dimensional real parameter and target spaces. Stein–
Street §9.2 via the genuine ℓ¹ analytic division proof, not a postulated
Noetherian ring or rank-constant basis. -/
theorem paperMultiActualDegreeFilteredAnalyticGerm_exists_dot
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E] {I : Type*} {s : ℕ}
    (d : I→PaperMultiExponentDot s) (f : I→X→E) (p : X)
    (hf : ∀ i,AnalyticAt ℝ (f i) p) :
    Nonempty (PaperMultiDegreeFilteredAnalyticGermDot d f p) := by
  classical
  let n := Module.finrank ℝ X
  let m := Module.finrank ℝ E
  let eX : X ≃L[ℝ] (Fin n→ℝ) := (Module.finBasis ℝ X).equivFun.toContinuousLinearEquiv
  let eE : E ≃L[ℝ] (Fin m→ℝ) := (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv
  let A (y : Fin n→ℝ) := p+eX.symm y
  have hA : AnalyticAt ℝ A 0 :=
    (analyticAt_const : AnalyticAt ℝ (fun _ : Fin n→ℝ => p) 0).add
      (eX.symm.toContinuousLinearMap.analyticAt 0)
  have hA₀ : A 0=p := by simp [A]
  let g (i : I) (y : Fin n→ℝ) := eE (f i (A y))
  have hg (i : I) : AnalyticAt ℝ (g i) 0 := by
    have h' : AnalyticAt ℝ (f i) (A 0) := hA₀.symm ▸ hf i
    exact (eE.toContinuousLinearMap.analyticAt (f i (A 0))).comp (f:=fun z => f i (A z)) (x:=0) (h'.comp hA)
  obtain ⟨T,hT⟩ := paperMultiAnalyticDegreeFiltered_finite_original_dot d g hg
  let L₀ (i : I) := Classical.choose (hT i)
  have hL₀ (i : I) := Classical.choose_spec (hT i)
  let c (u : X) := eX (u-p)
  have hc : Continuous c := eX.continuous.comp (continuous_id.sub continuous_const)
  have hc₀ : c p=0 := by simp [c]
  have htend : Tendsto c (𝓝 p) (𝓝 0) := hc₀ ▸ hc.continuousAt
  have hcA : AnalyticAt ℝ c p :=
    (eX.toContinuousLinearMap.analyticAt (p-p)).comp (f:=fun u : X => u-p) (x:=p) (analyticAt_id.sub analyticAt_const)
  let C (a : (PaperMultiExponentDot n→ℝ)×I) : ((X→ℝ)×I) :=
    ((fun u => paperMultiScalarEvalDot a.1 (c u)),a.2)
  let L (i : I) := (L₀ i).map C
  refine ⟨⟨T,L,?_,?_⟩⟩
  · intro i a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    have h := (hL₀ i).1 b hb
    have h' : AnalyticAt ℝ (paperMultiScalarEvalDot b.1) (c p) := hc₀.symm ▸ h.1
    exact ⟨h'.comp hcA,h.2⟩
  · intro i
    have hEq : ∀ᶠ u in 𝓝 p,g i (c u)=
        ((L₀ i).map (fun a => paperMultiScalarEvalDot a.1 (c u) • g a.2 (c u))).sum :=
      htend.eventually (hL₀ i).2
    filter_upwards [hEq] with u hu
    have hU : A (c u)=u := by
      change p+eX.symm (eX (u-p))=u
      rw [eX.symm_apply_apply,add_comm,sub_add_cancel]
    apply eE.injective
    simp only [L,List.map_map,Function.comp_def,C,map_list_sum,map_smul]
    simpa only [g,hU] using hu

/-- The requested finite list of vectors is selected AFTER the finite
original family (e.g. all bracket pairs of selected generators, and all
words used by finitely selected time slices). One common closed ball
supports exactly these true finite representations and their analytic
scalar coefficients. No infinite intersection of germs. -/
theorem paperMultiDegreeFilteredAnalyticGerm_finite_collar_dot
    {I : Type*} {s : ℕ} (d : I→PaperMultiExponentDot s) (f : I→X→E) (p : X)
    (D : PaperMultiDegreeFilteredAnalyticGermDot d f p) (J : Finset I) :
    ∃ r : ℝ,0<r ∧ ∀ i∈J,
      (∀ a∈D.representation i,AnalyticOnNhd ℝ a.1 (Metric.closedBall p r)) ∧
      ∀ u∈Metric.closedBall p r,
        f i u=((D.representation i).map (fun a => a.1 u • f a.2 u)).sum := by
  classical
  have hAll : ∀ᶠ u in 𝓝 p,∀ i∈J,
      (∀ a∈D.representation i,AnalyticAt ℝ a.1 u) ∧
      f i u=((D.representation i).map (fun a => a.1 u • f a.2 u)).sum := by
    induction J using Finset.induction_on with
    | empty => exact Filter.Eventually.of_forall (by simp)
    | @insert i J hi ih =>
        have ha := paperMultiFiniteAnalytic_joint_eventually_dot p (D.representation i)
          (fun a ha => (D.analyticDegree i a ha).1)
        filter_upwards [ha,D.exactGerm i,ih] with u huA huEq huTail
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨huA,huEq⟩
        · exact huTail j hj
  obtain ⟨R,hR,hB⟩ := Metric.mem_nhds_iff.mp hAll
  let r := R/2
  have hr : 0<r := div_pos hR (by norm_num)
  have hrR : r<R := by dsimp [r]; linarith
  refine ⟨r,hr,?_⟩
  intro i hi
  constructor
  · intro a ha u hu
    exact (hB (lt_of_le_of_lt hu hrR) i hi).1 a ha
  · intro u hu
    exact (hB (lt_of_le_of_lt hu hrR) i hi).2

#print axioms paperMultiActualDegreeFilteredAnalyticGerm_exists_dot
#print axioms paperMultiDegreeFilteredAnalyticGerm_finite_collar_dot

end Wigner.SupplementPV.AnalyticGerms
