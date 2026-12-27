module
public import SupplementHalfCurveDerivative
public import WignerSupplementOneParameterActualBracketWordFamilyDot
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

@[expose] public section
noncomputable section
namespace Wigner.Supplement51.Parametric
open Filter Set Wigner.SupplementPV
open scoped Topology

section Expression
variable {G E X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- An actual group expression through identity. Continuity of the
group representative and analyticity of its real chart coordinates
are kept separately, so local inverse validity is never inferred
from an arbitrary totalized chart outside its source. -/
structure OneParamChartAnalyticExprDot (f : X → G) (x : X) : Prop where
  identity : f x = 1
  continuous_at : ContinuousAt f x
  analytic : AnalyticAt ℝ (fun y => C.chart (f y)) x

theorem oneParamChartExpr_source_dot {f : X → G} {x : X}
    (h : OneParamChartAnalyticExprDot C f x) :
    ∀ᶠ y in 𝓝 x, f y ∈ C.chart.source := by
  have ht : Tendsto f (𝓝 x) (𝓝 (1:G)) := by
    simpa only [h.identity] using h.continuous_at.tendsto
  exact ht.eventually (C.chart.open_source.mem_nhds C.one_mem)

/-- Actual chart representatives of analytic coordinate expressions
through zero are analytic group expressions. The right inverse is
used only on the genuine open target. -/
theorem oneParamChartExpr_symm_dot {u : X → E} {x : X}
    (h₀ : u x = 0) (hu : AnalyticAt ℝ u x) :
    OneParamChartAnalyticExprDot C (fun y => C.chart.symm (u y)) x := by
  obtain ⟨ht,he⟩ := paper_chart_identity C
  have hAt : ContinuousAt C.chart.symm (u x) := by
    rw [h₀]
    exact C.chart.continuousAt_symm ht
  have huT : Tendsto u (𝓝 x) (𝓝 (0:E)) := by
    simpa only [h₀] using hu.continuousAt.tendsto
  refine ⟨by rw [h₀,he],hAt.comp hu.continuousAt,?_⟩
  apply hu.congr
  filter_upwards [huT.eventually (C.chart.open_target.mem_nhds ht)] with y hy
  exact (C.chart.right_inv hy).symm

theorem oneParamChartExpr_mul_dot {f g : X → G} {x : X}
    (hf : OneParamChartAnalyticExprDot C f x) (hg : OneParamChartAnalyticExprDot C g x) :
    OneParamChartAnalyticExprDot C (fun y => f y*g y) x := by
  let F := fun y => C.chart (f y)
  let H := fun y => C.chart (g y)
  have hF₀ : F x = 0 := by simp [F,hf.identity,C.chart_one]
  have hH₀ : H x = 0 := by simp [H,hg.identity,C.chart_one]
  have hM : AnalyticAt ℝ (paperChartProduct C) (F x,H x) := by
    rw [hF₀,hH₀]
    exact C.mul_analytic
  have hA : AnalyticAt ℝ (fun y => paperChartProduct C (F y,H y)) x :=
    hM.comp₂ hf.analytic hg.analytic
  refine ⟨by simp [hf.identity,hg.identity],hf.continuous_at.mul hg.continuous_at,?_⟩
  apply hA.congr
  filter_upwards [oneParamChartExpr_source_dot C hf,oneParamChartExpr_source_dot C hg] with y hyf hyg
  change C.chart (C.chart.symm (C.chart (f y))*C.chart.symm (C.chart (g y))) =
    C.chart (f y*g y)
  rw [C.chart.left_inv hyf,C.chart.left_inv hyg]

theorem oneParamChartExpr_inv_dot {f : X → G} {x : X}
    (h : OneParamChartAnalyticExprDot C f x) :
    OneParamChartAnalyticExprDot C (fun y => (f y)⁻¹) x := by
  let F := fun y => C.chart (f y)
  let I := fun z : E => C.chart ((C.chart.symm z)⁻¹)
  have hF₀ : F x = 0 := by simp [F,h.identity,C.chart_one]
  have hi : AnalyticAt ℝ I (F x) := by rw [hF₀]; exact C.inv_analytic
  have hA : AnalyticAt ℝ (fun y => I (F y)) x := hi.comp h.analytic
  refine ⟨by simp [h.identity],h.continuous_at.inv,?_⟩
  apply hA.congr
  filter_upwards [oneParamChartExpr_source_dot C h] with y hy
  change C.chart ((C.chart.symm (C.chart (f y)))⁻¹) = C.chart ((f y)⁻¹)
  rw [C.chart.left_inv hy]

end Expression

section Adjoint
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E)

/-- Literal group conjugation in the actual local chart. The order
(g_x g_y) g_x⁻¹ is the usual adjoint convention. -/
def oneParamActualChartConjugationDot (z : E×E) : E :=
  C.chart ((C.chart.symm z.1*C.chart.symm z.2)*(C.chart.symm z.1)⁻¹)

theorem oneParamActualChartConjugation_analytic_dot :
    AnalyticAt ℝ (oneParamActualChartConjugationDot C) (0:E×E) := by
  have hF : AnalyticAt ℝ (fun z : E×E => z.1) 0 :=
    (ContinuousLinearMap.fst ℝ E E).analyticAt (0:E×E)
  have hH : AnalyticAt ℝ (fun z : E×E => z.2) 0 :=
    (ContinuousLinearMap.snd ℝ E E).analyticAt (0:E×E)
  have hf := oneParamChartExpr_symm_dot C (show (0:E×E).1=0 from rfl) hF
  have hg := oneParamChartExpr_symm_dot C (show (0:E×E).2=0 from rfl) hH
  exact (oneParamChartExpr_mul_dot C (oneParamChartExpr_mul_dot C hf hg)
    (oneParamChartExpr_inv_dot C hf)).analytic

/-- Taking the right partial derivative of a map on E×E is a genuine
continuous linear operation on its Fréchet derivative. -/
def oneParamChartRightPartialMapDot (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ((E×E) →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) :=
  ContinuousLinearMap.precomp E (ContinuousLinearMap.inr ℝ E E)

/-- The actual local adjoint map in real coordinates, regarded as a
continuous linear map in its tangent argument. -/
def oneParamActualChartAdDot (x : E) : E →L[ℝ] E :=
  oneParamChartRightPartialMapDot E (fderiv ℝ (oneParamActualChartConjugationDot C) (x,0))

theorem oneParamActualChartAd_analytic_dot :
    AnalyticAt ℝ (oneParamActualChartAdDot C) (0:E) := by
  have h := (oneParamActualChartConjugation_analytic_dot C).fderiv
  have hD : AnalyticAt ℝ (fun x : E => fderiv ℝ (oneParamActualChartConjugationDot C) (x,0)) 0 :=
    h.compContinuousLinearMap (u:=ContinuousLinearMap.inl ℝ E E)
  exact ((oneParamChartRightPartialMapDot E).analyticAt _).comp hD

/-- The preceding adjoint field is exactly the true derivative of
the actual chart conjugation with the first group factor fixed,
on a genuine neighborhood, not merely a formal partial derivative. -/
theorem oneParamActualChartAd_eq_partial_dot :
    oneParamActualChartAdDot C =ᶠ[𝓝 (0:E)]
      fun x => fderiv ℝ (fun y : E =>
        C.chart ((C.chart.symm x*C.chart.symm y)*(C.chart.symm x)⁻¹)) 0 := by
  let H := oneParamActualChartConjugationDot C
  have hH : AnalyticAt ℝ H (0:E×E) := oneParamActualChartConjugation_analytic_dot C
  have ht : Tendsto (fun x : E => (x,0)) (𝓝 0) (𝓝 (0:E×E)) :=
    (ContinuousLinearMap.inl ℝ E E).continuous.continuousAt.tendsto
  filter_upwards [ht.eventually hH.eventually_analyticAt] with x hx
  let L := fun y : E => (x,y)
  have hL : HasFDerivAt L (ContinuousLinearMap.inr ℝ E E) (0:E) :=
    (hasFDerivAt_const (𝕜:=ℝ) x (0:E)).prodMk (hasFDerivAt_id (𝕜:=ℝ) (0:E))
  have hHD : HasFDerivAt H (fderiv ℝ H (x,0)) (x,0) := hx.differentiableAt.hasFDerivAt
  have hd := hHD.comp (f := L) (0:E) hL
  exact hd.fderiv.symm

/-- The actual adjoint differential at the identity, as a constant
continuous bilinear operation. This is the intrinsic local
adjoint-differential bracket in the chosen tangent coordinates.
The theorem below identifies the actual group derivative; it does
not assert a separately proved Jacobi identity or BCH theorem. -/
def oneParamActualChartBracketDot : E →L[ℝ] E →L[ℝ] E :=
  fderiv ℝ (oneParamActualChartAdDot C) 0

theorem oneParamActualChartBracket_hasFDerivAt_ad_dot :
    HasFDerivAt (fun x : E => fderiv ℝ (fun y : E =>
      C.chart ((C.chart.symm x*C.chart.symm y)*(C.chart.symm x)⁻¹)) 0)
      (oneParamActualChartBracketDot C) 0 :=
  (oneParamActualChartAd_analytic_dot C).differentiableAt.hasFDerivAt.congr_of_eventuallyEq
    (oneParamActualChartAd_eq_partial_dot C).symm

theorem oneParamActualChartBracket_directional_ad_dot (u v : E) :
    oneParamActualChartBracketDot C u v =
      fderiv ℝ (fun x : E => (fderiv ℝ (fun y : E =>
        C.chart ((C.chart.symm x*C.chart.symm y)*(C.chart.symm x)⁻¹)) 0) v) 0 u := by
  let V : (E →L[ℝ] E) →L[ℝ] E := ContinuousLinearMap.apply ℝ E v
  have h := V.hasFDerivAt.comp (0:E) (oneParamActualChartBracket_hasFDerivAt_ad_dot C)
  exact (DFunLike.congr_fun h.fderiv u).symm

/-- Express the genuine adjoint differential in any fixed continuous
linear coordinate equivalence. There is no parameter-dependent
inverse frame or rank assertion in this change of basis. -/
def oneParamActualChartCoordinateBracketDot {m : ℕ} (e : E ≃L[ℝ] (Fin m→ℝ)) :
    (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) →L[ℝ] (Fin m→ℝ) :=
  let P : (E→L[ℝ] E) →L[ℝ] ((Fin m→ℝ)→L[ℝ] E) :=
    ContinuousLinearMap.precomp E e.symm.toContinuousLinearMap
  let Q : ((Fin m→ℝ)→L[ℝ] E) →L[ℝ] ((Fin m→ℝ)→L[ℝ] (Fin m→ℝ)) :=
    ContinuousLinearMap.postcomp (Fin m→ℝ) e.toContinuousLinearMap
  Q.comp (P.comp ((oneParamActualChartBracketDot C).comp e.symm.toContinuousLinearMap))

theorem oneParamActualChartCoordinateBracket_apply_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (u v : Fin m→ℝ) :
    oneParamActualChartCoordinateBracketDot C e u v =
      e (oneParamActualChartBracketDot C (e.symm u) (e.symm v)) := rfl

end Adjoint

section ActualFamily
variable {G E : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (C : PaperLocalAnalyticGroupChartDot G E) (g : ℝ → ℝ → G)

/-- The actual local line-body word chart can now use the real
adjoint differential from its very own analytic group chart.
No externally supplied bilinear constant or numerical rank is used.
Further Lie-theoretic identities and uniform geometric smoothing
are separate obligations. -/
theorem oneParamLine_intrinsic_adjoint_word_bodyChart_dot {m : ℕ}
    (e : E ≃L[ℝ] (Fin m→ℝ)) (K : Set ℝ)
    (hg : PaperAnalyticGroupFamilyDot C K g) (p : ℝ) (hp : p ∈ K) :
    Nonempty (OneParamWordBodyChartDot
      (oneParamLineBodyCoordinateDot C g e.toContinuousLinearMap) p
      (oneParamActualChartCoordinateBracketDot C e)) :=
  oneParamLine_actual_word_bodyChart_dot C g e.toContinuousLinearMap
    (oneParamActualChartCoordinateBracketDot C e) K hg p hp

/-- Every finite-dimensional real tangent space has the required
fixed coordinate equivalence; no uniform parameter-dependent choice
of numerical basis is made. -/
def oneParamActualChartCoordinateEquivDot (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    E ≃L[ℝ] (Fin (Module.finrank ℝ E)→ℝ) :=
  (Module.finBasis ℝ E).equivFunL

theorem oneParamLine_intrinsic_adjoint_word_bodyChart_finrank_dot (K : Set ℝ)
    (hg : PaperAnalyticGroupFamilyDot C K g) (p : ℝ) (hp : p ∈ K) :
    Nonempty (OneParamWordBodyChartDot
      (oneParamLineBodyCoordinateDot C g (oneParamActualChartCoordinateEquivDot E).toContinuousLinearMap) p
      (oneParamActualChartCoordinateBracketDot C (oneParamActualChartCoordinateEquivDot E))) :=
  oneParamLine_intrinsic_adjoint_word_bodyChart_dot C g (oneParamActualChartCoordinateEquivDot E) K hg p hp

end ActualFamily

#check OneParamChartAnalyticExprDot
#print axioms OneParamChartAnalyticExprDot
#check oneParamChartExpr_source_dot
#print axioms oneParamChartExpr_source_dot
#check oneParamChartExpr_symm_dot
#print axioms oneParamChartExpr_symm_dot
#check oneParamChartExpr_mul_dot
#print axioms oneParamChartExpr_mul_dot
#check oneParamChartExpr_inv_dot
#print axioms oneParamChartExpr_inv_dot
#check oneParamActualChartConjugationDot
#print axioms oneParamActualChartConjugationDot
#check oneParamActualChartConjugation_analytic_dot
#print axioms oneParamActualChartConjugation_analytic_dot
#check oneParamChartRightPartialMapDot
#print axioms oneParamChartRightPartialMapDot
#check oneParamActualChartAdDot
#print axioms oneParamActualChartAdDot
#check oneParamActualChartAd_analytic_dot
#print axioms oneParamActualChartAd_analytic_dot
#check oneParamActualChartAd_eq_partial_dot
#print axioms oneParamActualChartAd_eq_partial_dot
#check oneParamActualChartBracketDot
#print axioms oneParamActualChartBracketDot
#check oneParamActualChartBracket_hasFDerivAt_ad_dot
#print axioms oneParamActualChartBracket_hasFDerivAt_ad_dot
#check oneParamActualChartBracket_directional_ad_dot
#print axioms oneParamActualChartBracket_directional_ad_dot
#check oneParamActualChartCoordinateBracketDot
#print axioms oneParamActualChartCoordinateBracketDot
#check oneParamActualChartCoordinateBracket_apply_dot
#print axioms oneParamActualChartCoordinateBracket_apply_dot
#check oneParamLine_intrinsic_adjoint_word_bodyChart_dot
#print axioms oneParamLine_intrinsic_adjoint_word_bodyChart_dot
#check oneParamActualChartCoordinateEquivDot
#print axioms oneParamActualChartCoordinateEquivDot
#check oneParamLine_intrinsic_adjoint_word_bodyChart_finrank_dot
#print axioms oneParamLine_intrinsic_adjoint_word_bodyChart_finrank_dot

end Wigner.Supplement51.Parametric
