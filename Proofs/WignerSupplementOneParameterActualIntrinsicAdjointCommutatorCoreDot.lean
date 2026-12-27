module
public import WignerSupplementOneParameterActualGroupIncrementCalculusDot
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.NormedSpace

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology

section Intrinsic
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Actual group elements near identity have differentiable
literal conjugation at identity. This is the previously proved
chart-near-zero property transported through actual chart source
membership, not an assumed globally smooth group operation. -/
theorem oneParamActualGroupConjugation_near_one_differentiable_dot :
    ∀ᶠ a in 𝓝 (1:G),DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0 := by
  have ht : Tendsto C.chart (𝓝 (1:G)) (𝓝 (0:E)) := by
    simpa only [C.chart_one] using (C.chart.continuousAt C.one_mem).tendsto
  filter_upwards [ht.eventually (oneParamActualGroupConjugation_near_chart_differentiable_dot C),
    C.chart.open_source.mem_nhds C.one_mem] with a ha hs
  change DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (C.chart.symm (C.chart a))) 0 at ha
  rwa [C.chart.left_inv hs] at ha

/-- Ordered conjugation of a tangent operator by the actual
adjoints of a group element and its literal inverse. -/
def oneParamActualGroupAdSandwichDot (a : G) :
    (E→L[ℝ]E) →L[ℝ] (E→L[ℝ]E) :=
  (ContinuousLinearMap.precomp E (oneParamActualGroupAdDot C a⁻¹)).comp
    (ContinuousLinearMap.postcomp E (oneParamActualGroupAdDot C a))

/-- Literal local group Ad covariance near the identity coordinate.
Both adjoints of the fixed group element are genuine derivative
operators. The conjugated group point lies in the actual chart
source, so the chart inverse is used only on a real neighborhood.
The ordered law is the genuine Ad(ab)=Ad(a)∘Ad(b). -/
theorem oneParamActualChartAd_covariance_eventually_dot (a : G)
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a⁻¹) 0) :
    (fun x : E=>oneParamActualChartAdDot C (oneParamActualGroupConjugationDot C a x)) =ᶠ[𝓝 0]
      oneParamActualGroupAdSandwichDot C a ∘ oneParamActualChartAdDot C := by
  let H := oneParamActualGroupConjugationDot C a
  have hH₀ : H 0=0 := oneParamActualGroupConjugation_zero_dot C a
  have hT : Tendsto H (𝓝 0) (𝓝 (0:E)) := by
    simpa only [oneParamActualGroupConjugation_zero_dot] using ha.continuousAt.tendsto
  have hEq := oneParamActualGroupAd_eq_chart_eventually_dot C
  filter_upwards [hEq.comp_tendsto hT,hEq,
    oneParamActualGroupConjugation_near_chart_differentiable_dot C,
    oneParamActualGroupConjugation_source_dot C a] with x hConjEq hEqx hDiffx hSrc
  change oneParamActualGroupAdDot C
      (C.chart.symm (C.chart ((a*C.chart.symm x)*a⁻¹))) =
      oneParamActualChartAdDot C (H x) at hConjEq
  rw [C.chart.left_inv hSrc] at hConjEq
  have hDiffProduct : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C (a*C.chart.symm x)) 0 :=
    (oneParamActualGroupConjugation_mul_hasFDerivAt_dot C ha hDiffx).differentiableAt
  change oneParamActualChartAdDot C (H x)=
    ((oneParamActualGroupAdDot C a).comp (oneParamActualChartAdDot C x)).comp
      (oneParamActualGroupAdDot C a⁻¹)
  rw [←hConjEq,oneParamActualGroupAd_mul_dot C hDiffProduct hi,
    oneParamActualGroupAd_mul_dot C ha hDiffx,hEqx]

/-- The actual adjoint-differential bracket is covariant under
genuine adjoint action. Differentiate the previous *true local*
covariance identity at the real identity coordinate. No Jacobi,
BCH, or externally imposed Lie structure is used. -/
theorem oneParamActualChartBracket_covariance_dot (a : G)
    (ha : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a) 0)
    (hi : DifferentiableAt ℝ (oneParamActualGroupConjugationDot C a⁻¹) 0) (u : E) :
    oneParamActualChartBracketDot C (oneParamActualGroupAdDot C a u)=
      ((oneParamActualGroupAdDot C a).comp (oneParamActualChartBracketDot C u)).comp
        (oneParamActualGroupAdDot C a⁻¹) := by
  let H := oneParamActualGroupConjugationDot C a
  let B := oneParamActualChartBracketDot C
  let S := oneParamActualGroupAdSandwichDot C a
  have hD : HasFDerivAt (oneParamActualChartAdDot C) B (0:E) :=
    (oneParamActualChartAd_analytic_dot C).differentiableAt.hasFDerivAt
  have hD' : HasFDerivAt (oneParamActualChartAdDot C) B (H 0) := by
    rw [show H 0=0 from oneParamActualGroupConjugation_zero_dot C a]
    exact hD
  have hH : HasFDerivAt H (oneParamActualGroupAdDot C a) 0 := ha.hasFDerivAt
  have hL := hD'.comp (0:E) hH
  have hR := S.hasFDerivAt.comp (0:E) hD
  have hEq := oneParamActualChartAd_covariance_eventually_dot C a ha hi
  have h : B.comp (oneParamActualGroupAdDot C a)=S.comp B :=
    hL.unique (hR.congr_of_eventuallyEq hEq)
  exact DFunLike.congr_fun h u

/-- Actual straight tangent line in the real identity chart, with
literal inverse chart and genuine coordinate derivative at zero. -/
def oneParamActualChartAxisGroupDot (w : E) (t : ℝ) : G :=
  C.chart.symm (t • w)

theorem oneParamActualChartAxisGroup_increment_dot (w : E) :
    oneParamActualChartAxisGroupDot C w 0=1 ∧
    ContinuousAt (oneParamActualChartAxisGroupDot C w) 0 ∧
    HasDerivAt (fun t : ℝ=>C.chart (oneParamActualChartAxisGroupDot C w t)) w 0 := by
  obtain ⟨htar,hInv⟩ := paper_chart_identity C
  let L := fun t : ℝ=>t • w
  let a := oneParamActualChartAxisGroupDot C w
  have hL : HasDerivAt L w 0 := by
    simpa only [id,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const w
  have hL₀ : L 0=0 := zero_smul ℝ w
  have ha₀ : a 0=1 := by
    change C.chart.symm (L 0)=1
    rw [hL₀,hInv]
  have hAt : ContinuousAt C.chart.symm (L 0) := by
    rw [hL₀]
    exact C.chart.continuousAt_symm htar
  have hc : ContinuousAt a 0 := hAt.comp hL.continuousAt
  have hLt : Tendsto L (𝓝 0) (𝓝 (0:E)) := by
    simpa only [hL₀] using hL.continuousAt.tendsto
  have hS := hLt.eventually (C.chart.open_target.mem_nhds htar)
  have he : (fun t : ℝ=>C.chart (a t))=ᶠ[𝓝 0] L := by
    filter_upwards [hS] with t ht
    exact C.chart.right_inv ht
  exact ⟨ha₀,hc,hL.congr_of_eventuallyEq he⟩

/-- The genuine adjoint along the actual axis group curve has
derivative dAd(w), and that of the literal inverse has derivative
−dAd(w), by the actual inverse increment calculus. -/
theorem oneParamActualChartAxisGroup_adjoint_derivatives_dot (w : E) :
    HasDerivAt (fun t : ℝ=>oneParamActualGroupAdDot C (oneParamActualChartAxisGroupDot C w t))
      (oneParamActualChartBracketDot C w) 0 ∧
    HasDerivAt (fun t : ℝ=>oneParamActualGroupAdDot C ((oneParamActualChartAxisGroupDot C w t)⁻¹))
      (-(oneParamActualChartBracketDot C w)) 0 := by
  let a := oneParamActualChartAxisGroupDot C w
  obtain ⟨h₀,hc,hd⟩ := oneParamActualChartAxisGroup_increment_dot C w
  have hOne := (oneParamActualGroupConjugation_near_one_differentiable_dot C).self_of_nhds
  have hAd := oneParamActualGroupAd_along_increment_dot C (1:G) a w hOne h₀ hc hd
  have hi := oneParamActualInverseIncrement_hasDerivAt_dot C a w h₀ hc hd
  have hi₀ : (a 0)⁻¹=1 := by simp [a,h₀]
  have hInv := oneParamActualGroupAd_along_increment_dot C (1:G) (fun s=>(a s)⁻¹)
    (-w) hOne hi₀ hc.inv hi
  refine ⟨?_,?_⟩
  · simpa only [one_mul,oneParamActualGroupAd_one_dot,ContinuousLinearMap.id_comp] using hAd
  · simpa only [one_mul,oneParamActualGroupAd_one_dot,ContinuousLinearMap.id_comp,map_neg] using hInv

/-- Actual commutator identity of the intrinsic adjoint differential,
derived by differentiating the *true covariance* along the actual
straight chart group curve. The inverse derivative supplies the
minus sign. This is precisely the ad-bracket commutator needed by
the finite polynomial word certificate; no artificial Lie
algebra instance or separate unsolicited Jacobi axiom. -/
theorem oneParamActualChartBracket_commutator_dot (w u : E) :
    oneParamActualChartBracketDot C (oneParamActualChartBracketDot C w u)=
      (oneParamActualChartBracketDot C w).comp (oneParamActualChartBracketDot C u)-
        (oneParamActualChartBracketDot C u).comp (oneParamActualChartBracketDot C w) := by
  let a := oneParamActualChartAxisGroupDot C w
  let B := oneParamActualChartBracketDot C
  let L := fun t : ℝ=>oneParamActualGroupAdDot C (a t)
  let R := fun t : ℝ=>oneParamActualGroupAdDot C ((a t)⁻¹)
  obtain ⟨h₀,hc,_⟩ := oneParamActualChartAxisGroup_increment_dot C w
  obtain ⟨hL,hR⟩ := oneParamActualChartAxisGroup_adjoint_derivatives_dot C w
  have hL' : HasDerivAt L (B w) 0 := hL
  have hR' : HasDerivAt R (-(B w)) 0 := hR
  have hL₀ : L 0=1 := by
    change oneParamActualGroupAdDot C (a 0)=ContinuousLinearMap.id ℝ E
    unfold a; rw [h₀,oneParamActualGroupAd_one_dot]
  have hR₀ : R 0=1 := by
    change oneParamActualGroupAdDot C ((a 0)⁻¹)=ContinuousLinearMap.id ℝ E
    unfold a; rw [h₀,inv_one,oneParamActualGroupAd_one_dot]
  have hT : Tendsto a (𝓝 0) (𝓝 (1:G)) := by simpa only [h₀] using hc.tendsto
  have hTi : Tendsto (fun t : ℝ=>(a t)⁻¹) (𝓝 0) (𝓝 (1:G)) := by
    simpa only [inv_one] using hT.inv
  have hDiff := oneParamActualGroupConjugation_near_one_differentiable_dot C
  have hEq : (fun t : ℝ=>B (L t u))=ᶠ[𝓝 0] (fun t=>L t*B u*R t) := by
    filter_upwards [hT.eventually hDiff,hTi.eventually hDiff] with t ha hi
    exact oneParamActualChartBracket_covariance_dot C (a t) ha hi u
  let ev : (E→L[ℝ]E)→L[ℝ] E := ContinuousLinearMap.apply ℝ E u
  have hEval : HasDerivAt (fun t : ℝ=>L t u) (B w u) 0 :=
    ev.hasFDerivAt.comp_hasDerivAt 0 hL'
  have hLeft : HasDerivAt (fun t : ℝ=>B (L t u)) (B (B w u)) 0 :=
    B.hasFDerivAt.comp_hasDerivAt 0 hEval
  have hProd := (hL'.mul_const (B u)).mul hR'
  have hRight : HasDerivAt (fun t : ℝ=>L t*B u*R t) (B w*B u-B u*B w) 0 := by
    simpa only [hL₀,hR₀,mul_one,one_mul,mul_neg,sub_eq_add_neg] using! hProd
  exact hLeft.unique (hRight.congr_of_eventuallyEq hEq)

/-- The same genuine commutator identity in any fixed ambient
finite real coordinate equivalence. -/
theorem oneParamActualChartCoordinateBracket_commutator_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (w u : Fin m→ℝ) :
    oneParamActualChartCoordinateBracketDot C e (oneParamActualChartCoordinateBracketDot C e w u)=
      (oneParamActualChartCoordinateBracketDot C e w).comp (oneParamActualChartCoordinateBracketDot C e u)-
        (oneParamActualChartCoordinateBracketDot C e u).comp (oneParamActualChartCoordinateBracketDot C e w) := by
  let D := oneParamActualChartCoordinateBracketDot C e
  apply ContinuousLinearMap.ext
  intro v
  change D (D w u) v=D w (D u v)-D u (D w v)
  simp only [D,oneParamActualChartCoordinateBracket_apply_dot,e.symm_apply_apply]
  rw [←map_sub]
  have h := DFunLike.congr_fun (oneParamActualChartBracket_commutator_dot C (e.symm w) (e.symm u)) (e.symm v)
  exact congrArg e h

end Intrinsic
#check oneParamActualGroupConjugation_near_one_differentiable_dot
#print axioms oneParamActualGroupConjugation_near_one_differentiable_dot
#check oneParamActualGroupAdSandwichDot
#print axioms oneParamActualGroupAdSandwichDot
#check oneParamActualChartAd_covariance_eventually_dot
#print axioms oneParamActualChartAd_covariance_eventually_dot
#check oneParamActualChartBracket_covariance_dot
#print axioms oneParamActualChartBracket_covariance_dot
#check oneParamActualChartAxisGroupDot
#print axioms oneParamActualChartAxisGroupDot
#check oneParamActualChartAxisGroup_increment_dot
#print axioms oneParamActualChartAxisGroup_increment_dot
#check oneParamActualChartAxisGroup_adjoint_derivatives_dot
#print axioms oneParamActualChartAxisGroup_adjoint_derivatives_dot
#check oneParamActualChartBracket_commutator_dot
#print axioms oneParamActualChartBracket_commutator_dot
#check oneParamActualChartCoordinateBracket_commutator_dot
#print axioms oneParamActualChartCoordinateBracket_commutator_dot
end Wigner.Supplement51.Parametric
