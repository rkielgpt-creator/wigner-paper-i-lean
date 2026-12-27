module
public import WignerSupplementMultivariateActualLinePureAnalyticWordsDot
public import WignerPaperISteinStreetGradedBracketTableDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open scoped Topology BigOperators Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only finite requests after the actual finite original family is
selected: the leaves appearing in the actual finite velocity expansion,
and all literal bracket pairs of the selected pure original words. -/
noncomputable def paperMultiLineFiniteRequestsDot
    (T : Finset PaperMultiLinePureWordDot) (L : List (((X×ℝ)→ℝ)×ℕ)) :
    Finset PaperMultiLinePureWordDot :=
  ((L.map (fun a => paperMultiLinePureLeafDot a.2)).toFinset) ∪
    (T.product T).image (fun q => paperMultiLinePureBracketDot q.1 q.2)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem paperMultiLineFiniteRequests_leaf_dot
    (T : Finset PaperMultiLinePureWordDot) (L : List (((X×ℝ)→ℝ)×ℕ))
    (a : ((X×ℝ)→ℝ)×ℕ) (ha : a∈L) :
    paperMultiLinePureLeafDot a.2∈paperMultiLineFiniteRequestsDot T L := by
  classical
  exact Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨a,ha,rfl⟩))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem paperMultiLineFiniteRequests_bracket_dot
    (T : Finset PaperMultiLinePureWordDot) (L : List (((X×ℝ)→ℝ)×ℕ))
    (w v : T) : paperMultiLinePureBracketDot w.1 v.1∈paperMultiLineFiniteRequestsDot T L := by
  classical
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨(w.1,v.1),Finset.mem_product.mpr ⟨w.2,v.2⟩,rfl⟩)

/-- Both the actual finite velocity Taylor expansion and genuine analytic
degree-filtered pure original family, on ONE closed parameter collar for
the finite requests made after these two selections. The infinitely many
other germs are not asserted to have this common collar. -/
structure PaperMultiLineLocalAnalyticDataDot
    (B : E→L[ℝ] E→L[ℝ] E) (F : X→ℝ→E) (p : X) where
  body : PaperMultiLocalTimeExpansionDot F p
  degreeData : PaperMultiDegreeFilteredAnalyticGermDot paperMultiLineWordDegreeDot
    (paperMultiLinePureWordEvalDot B F) p
  radius : ℝ
  positive : 0<radius
  leBody : radius≤body.radius
  finiteRequests : ∀ w∈paperMultiLineFiniteRequestsDot degreeData.selected body.terms,
    (∀ a∈degreeData.representation w,
      AnalyticOnNhd ℝ a.1 (Metric.closedBall p radius)) ∧
    ∀ u∈Metric.closedBall p radius,
      paperMultiLinePureWordEvalDot B F w u=
        ((degreeData.representation w).map
          (fun a => a.1 u • paperMultiLinePureWordEvalDot B F a.2 u)).sum

/-- Select actual local one-axis pure analytic algebra at a truly joint
analytic velocity family. Finite original generators precede the choice
of finite bracket pairs and actual velocity expansion leaves; then
shrink their finitely many genuine analytic germs once. -/
theorem paperMultiLineLocalAnalyticData_exists_dot
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (B : E→L[ℝ] E→L[ℝ] E) (F : X→ℝ→E) (p : X)
    (hF : AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0)) :
    Nonempty (PaperMultiLineLocalAnalyticDataDot B F p) := by
  let D := Classical.choice (paperMultiLocalTimeExpansion_exists_dot F p hF)
  let G := Classical.choice (paperMultiActualDegreeFilteredAnalyticGerm_exists_dot
    paperMultiLineWordDegreeDot (paperMultiLinePureWordEvalDot B F) p
    (paperMultiLinePureWordEval_analyticAt_dot B F p hF))
  let J := paperMultiLineFiniteRequestsDot G.selected D.terms
  obtain ⟨r₀,hr₀,hJ⟩ := paperMultiDegreeFilteredAnalyticGerm_finite_collar_dot
    paperMultiLineWordDegreeDot (paperMultiLinePureWordEvalDot B F) p G J
  let r := min r₀ D.radius
  refine ⟨⟨D,G,r,lt_min hr₀ D.positive,min_le_right _ _,?_⟩⟩
  intro w hw
  have h := hJ w hw
  have hSub : Metric.closedBall p r⊆Metric.closedBall p r₀ :=
    fun u hu => (show dist u p≤r from hu).trans (min_le_left _ _)
  exact ⟨fun a ha u hu => h.1 a ha u (hSub hu),fun u hu => h.2 u (hSub hu)⟩

abbrev PaperMultiLineSelectedWordDot {B : E→L[ℝ] E→L[ℝ] E} {F : X→ℝ→E}
    {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p) : Type :=
  D.degreeData.selected

noncomputable def paperMultiLineRepresentationCoeffDot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (w : PaperMultiLinePureWordDot) (k : PaperMultiLineSelectedWordDot D) (u : X) : ℝ :=
  paperMultiIndexedAnalyticCoeffDot (D.degreeData.representation w) k.1 u

theorem paperMultiLineRepresentationCoeff_guard_dot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (w : PaperMultiLinePureWordDot) (k : PaperMultiLineSelectedWordDot D) (u : X)
    (h : ¬paperMultiLineWordWeightDot k.1≤paperMultiLineWordWeightDot w) :
    paperMultiLineRepresentationCoeffDot D w k u=0 :=
  paperMultiDegreeFiltered_aggregate_guard_dot paperMultiLineWordDegreeDot _ p D.degreeData w k.1 u
    (fun hle => h (hle 0))

theorem paperMultiLineRepresentationCoeff_analyticAt_dot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (w : PaperMultiLinePureWordDot)
    (hw : w∈paperMultiLineFiniteRequestsDot D.degreeData.selected D.body.terms)
    (k : PaperMultiLineSelectedWordDot D) (u : X) (hu : u∈Metric.closedBall p D.radius) :
    AnalyticAt ℝ (paperMultiLineRepresentationCoeffDot D w k) u :=
  paperMultiIndexedAnalyticCoeff_analyticAt_dot _ _ _
    (fun a ha => (D.finiteRequests w hw).1 a ha u hu)

theorem paperMultiLineRepresentationCoeff_exact_dot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (w : PaperMultiLinePureWordDot)
    (hw : w∈paperMultiLineFiniteRequestsDot D.degreeData.selected D.body.terms)
    (u : X) (hu : u∈Metric.closedBall p D.radius) :
    paperMultiLinePureWordEvalDot B F w u=
      ∑ k : PaperMultiLineSelectedWordDot D,paperMultiLineRepresentationCoeffDot D w k u •
        paperMultiLinePureWordEvalDot B F k.1 u := by
  rw [(D.finiteRequests w hw).2 u hu]
  exact paperMultiIndexedAnalyticCoeff_aggregate_dot D.degreeData.selected
    (D.degreeData.representation w) (paperMultiLinePureWordEvalDot B F) u
      (fun a ha => (D.degreeData.analyticDegree w a ha).2.1)

noncomputable def paperMultiLineBracketCoeffDot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (i j k : PaperMultiLineSelectedWordDot D) (u : X) : ℝ :=
  paperMultiLineRepresentationCoeffDot D (paperMultiLinePureBracketDot i.1 j.1) k u

theorem paperMultiLineBracketCoeff_analyticAt_dot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (i j k : PaperMultiLineSelectedWordDot D) (u : X) (hu : u∈Metric.closedBall p D.radius) :
    AnalyticAt ℝ (paperMultiLineBracketCoeffDot D i j k) u :=
  paperMultiLineRepresentationCoeff_analyticAt_dot D _
    (paperMultiLineFiniteRequests_bracket_dot _ _ i j) k u hu

/-- The Lie bracket acts on the same real vector space as the analytic
coefficient functions. Sharing the additive and scalar operations avoids
two unrelated module structures on the same carrier. -/
class PaperMultiLineRealLieSpaceDot (L : Type*) extends
    NormedAddCommGroup L, NormedSpace ℝ L, LieRing L, LieAlgebra ℝ L

/-- Exact finite graded bracket table at the actual parameter point,
assembled from genuinely analytic scalar coefficients of original words.
Only first weights participate. Its scalar functions are analytic on the
same local compact collar, and the degree bound is genuine. -/
theorem paperMultiLineBracketCoeff_gradedTable_dot {E : Type*} [PaperMultiLineRealLieSpaceDot E]
    (B : E→L[ℝ] E→L[ℝ] E) (hB : ∀ x y,B x y=⁅x,y⁆)
    (F : X→ℝ→E) (p : X) (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (u : X) (hu : u∈Metric.closedBall p D.radius) :
    gradedBracketTableDot
      (fun i : PaperMultiLineSelectedWordDot D => paperMultiLinePureWordEvalDot B F i.1 u)
      (fun i : PaperMultiLineSelectedWordDot D => (paperMultiLineWordWeightDot i.1,0))
      (fun i j k => paperMultiLineBracketCoeffDot D i j k u) := by
  constructor
  · intro i j k hne
    refine ⟨?_,Nat.zero_le _⟩
    by_contra h
    apply hne
    exact paperMultiLineRepresentationCoeff_guard_dot D (paperMultiLinePureBracketDot i.1 j.1) k u
      (by simpa only [paperMultiLineWordWeight_bracket_dot] using h)
  · intro i j
    change ⁅paperMultiLinePureWordEvalDot B F i.1 u,paperMultiLinePureWordEvalDot B F j.1 u⁆=_
    rw [← hB,← paperMultiLinePureWordEval_bracket_dot]
    exact paperMultiLineRepresentationCoeff_exact_dot D _
      (paperMultiLineFiniteRequests_bracket_dot _ _ i j) u hu

#print axioms paperMultiLineFiniteRequests_leaf_dot
#print axioms paperMultiLineFiniteRequests_bracket_dot
#print axioms paperMultiLineLocalAnalyticData_exists_dot
#print axioms paperMultiLineRepresentationCoeff_guard_dot
#print axioms paperMultiLineRepresentationCoeff_analyticAt_dot
#print axioms paperMultiLineRepresentationCoeff_exact_dot
#print axioms paperMultiLineBracketCoeff_analyticAt_dot
#print axioms paperMultiLineBracketCoeff_gradedTable_dot

end Wigner.SupplementPV.AnalyticGerms
