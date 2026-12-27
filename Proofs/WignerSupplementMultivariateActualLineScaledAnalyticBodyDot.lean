module
public import WignerSupplementMultivariateActualLineLocalAnalyticTableDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot WignerPaperISteinStreet
open scoped Topology BigOperators Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem paperMultiLineScaleTime_closedBall_dot (δ t r : ℝ)
    (hδ : δ∈Set.Icc (0:ℝ) 1) (ht : t∈Metric.closedBall (0:ℝ) r) :
    δ*t∈Metric.closedBall (0:ℝ) r := by
  have ht' : ‖t‖≤r := by simpa only [Metric.mem_closedBall,dist_zero_right] using ht
  change dist (δ*t) 0≤r
  rw [dist_zero_right,norm_mul,Real.norm_eq_abs,abs_of_nonneg hδ.1]
  exact (mul_le_of_le_one_left (norm_nonneg t) hδ.2).trans ht'

/-- Literal normalized scalar coefficient contributed by one actual
velocity Taylor expansion term to a selected original pure word.
Coordinates q=((u,δ),t). No division by δ: when a word degree is too
large its actual analytic representation coefficient is identically zero. -/
noncomputable def paperMultiLineBodyTermCoeffDot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (a : ((X×ℝ)→ℝ)×ℕ) (w : PaperMultiLineSelectedWordDot D)
    (q : (X×ℝ)×ℝ) : ℝ :=
  a.1 (q.1.1,q.1.2*q.2)*q.2^a.2*
    q.1.2^(a.2+1-paperMultiLineWordWeightDot w.1)*
      paperMultiLineRepresentationCoeffDot D (paperMultiLinePureLeafDot a.2) w q.1.1

noncomputable def paperMultiLineBodyScalarCoeffDot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (w : PaperMultiLineSelectedWordDot D) (q : (X×ℝ)×ℝ) : ℝ :=
  (D.body.terms.map (fun a => paperMultiLineBodyTermCoeffDot D a w q)).sum

/-- Each scalar coefficient of the actual scaled-body expansion is
analytic near each point of the closed physical parameter/scale/time
collar, INCLUDING δ=0. Both the underlying coefficient and the analytic
word representation are actual functions on the same selected collar. -/
theorem paperMultiLineBodyTermCoeff_analyticAt_dot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (a : ((X×ℝ)→ℝ)×ℕ) (ha : a∈D.body.terms) (w : PaperMultiLineSelectedWordDot D)
    (q : (X×ℝ)×ℝ) (hu : q.1.1∈Metric.closedBall p D.radius)
    (hδ : q.1.2∈Set.Icc (0:ℝ) 1) (ht : q.2∈Metric.closedBall (0:ℝ) D.radius) :
    AnalyticAt ℝ (paperMultiLineBodyTermCoeffDot D a w) q := by
  have hU : AnalyticAt ℝ (fun z : (X×ℝ)×ℝ => z.1.1) q :=
    ((ContinuousLinearMap.fst ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ (X×ℝ) ℝ)).analyticAt q
  have hD : AnalyticAt ℝ (fun z : (X×ℝ)×ℝ => z.1.2) q :=
    ((ContinuousLinearMap.snd ℝ X ℝ).comp (ContinuousLinearMap.fst ℝ (X×ℝ) ℝ)).analyticAt q
  have hT : AnalyticAt ℝ (fun z : (X×ℝ)×ℝ => z.2) q :=
    (ContinuousLinearMap.snd ℝ (X×ℝ) ℝ).analyticAt q
  have hScale := paperMultiLineScaleTime_closedBall_dot q.1.2 q.2 D.radius hδ ht
  have hPair : (q.1.1,q.1.2*q.2)∈Metric.closedBall (p,(0:ℝ)) D.body.radius := by
    change dist (q.1.1,q.1.2*q.2) (p,(0:ℝ))≤D.body.radius
    rw [Prod.dist_eq]
    exact (max_le (show dist q.1.1 p≤D.radius from hu)
      (show dist (q.1.2*q.2) 0≤D.radius from hScale)).trans D.leBody
  have hA := (D.body.coefficientAnalytic a ha (q.1.1,q.1.2*q.2) hPair).comp
    (f := fun z : (X × ℝ) × ℝ => (z.1.1,z.1.2*z.2)) (x := q) (hU.prod (hD.mul hT))
  have hR := (paperMultiLineRepresentationCoeff_analyticAt_dot D
    (paperMultiLinePureLeafDot a.2) (paperMultiLineFiniteRequests_leaf_dot _ _ a ha)
      w q.1.1 hu).comp (f := fun z : (X × ℝ) × ℝ => z.1.1) (x := q) hU
  exact (((hA.mul (hT.pow a.2)).mul
    (hD.pow (a.2+1-paperMultiLineWordWeightDot w.1))).mul hR)

theorem paperMultiFiniteListScalarAnalyticSum_dot {I Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : List I) (f : I→Z→ℝ) (q : Z) (hL : ∀ i∈L,AnalyticAt ℝ (f i) q) :
    AnalyticAt ℝ (fun z => (L.map (fun i => f i z)).sum) q := by
  induction L with
  | nil =>
      change AnalyticAt ℝ (fun _ : Z => (0:ℝ)) q
      exact analyticAt_const
  | cons i L ih =>
      exact (hL i List.mem_cons_self).add
        (ih (fun j hj => hL j (List.mem_cons_of_mem _ hj)))

theorem paperMultiLineBodyScalarCoeff_analyticAt_dot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (w : PaperMultiLineSelectedWordDot D) (q : (X×ℝ)×ℝ)
    (hu : q.1.1∈Metric.closedBall p D.radius) (hδ : q.1.2∈Set.Icc (0:ℝ) 1)
    (ht : q.2∈Metric.closedBall (0:ℝ) D.radius) :
    AnalyticAt ℝ (paperMultiLineBodyScalarCoeffDot D w) q :=
  paperMultiFiniteListScalarAnalyticSum_dot D.body.terms
    (fun a => paperMultiLineBodyTermCoeffDot D a w) q
    (fun a ha => paperMultiLineBodyTermCoeff_analyticAt_dot D a ha w q hu hδ ht)

/-- Algebra of one actual velocity Taylor term under physical dilation.
Its power δ^(n+1) cancels only with a true lower-degree scaled original
word; every other coefficient is exactly zero. No inverse powers. -/
theorem paperMultiLineBodyTermCoeff_exact_dot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (a : ((X×ℝ)→ℝ)×ℕ) (ha : a∈D.body.terms)
    (u : X) (δ t : ℝ) (hu : u∈Metric.closedBall p D.radius) :
    δ • (a.1 (u,δ*t) • ((δ*t)^a.2 • ordinaryTaylorCoeffDot (F u) a.2)) =
      ∑ w : PaperMultiLineSelectedWordDot D,paperMultiLineBodyTermCoeffDot D a w ((u,δ),t) •
        (δ^paperMultiLineWordWeightDot w.1 • paperMultiLinePureWordEvalDot B F w.1 u) := by
  rw [← paperMultiLinePureWordEval_leaf_dot B F a.2 u]
  rw [paperMultiLineRepresentationCoeff_exact_dot D (paperMultiLinePureLeafDot a.2)
    (paperMultiLineFiniteRequests_leaf_dot _ _ a ha) u hu]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro w _
  by_cases hle : paperMultiLineWordWeightDot w.1≤a.2+1
  · have hPow : δ^(a.2+1-paperMultiLineWordWeightDot w.1)*
      δ^paperMultiLineWordWeightDot w.1=δ^(a.2+1) := by
        rw [← pow_add,Nat.sub_add_cancel hle]
    simp only [paperMultiLineBodyTermCoeffDot,smul_smul]
    congr 1
    rw [mul_pow]
    calc
      _ = a.1 (u,δ*t)*t^a.2*
        paperMultiLineRepresentationCoeffDot D (paperMultiLinePureLeafDot a.2) w u*δ^(a.2+1) := by
        rw [pow_succ]
        ring
      _ = _ := by rw [← hPow]; ring
  · have hZero : paperMultiLineRepresentationCoeffDot D (paperMultiLinePureLeafDot a.2) w u=0 :=
      paperMultiLineRepresentationCoeff_guard_dot D _ _ _
        (by simpa only [paperMultiLineWordWeight_leaf_dot] using hle)
    simp only [paperMultiLineBodyTermCoeffDot,hZero,zero_smul,smul_zero,mul_zero]

/-- Actual scaled velocity body on the full physical closed collar.
The finitely selected original pure words have exactly their true
positive powers of δ, and the scalar normalized coefficients are
the analytic functions from the preceding theorem. -/
theorem paperMultiLineBodyScalarCoeff_exact_dot {B : E→L[ℝ] E→L[ℝ] E}
    {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (u : X) (δ t : ℝ) (hu : u∈Metric.closedBall p D.radius)
    (hδ : δ∈Set.Icc (0:ℝ) 1) (ht : t∈Metric.closedBall (0:ℝ) D.radius) :
    δ • F u (δ*t)=
      ∑ w : PaperMultiLineSelectedWordDot D,paperMultiLineBodyScalarCoeffDot D w ((u,δ),t) •
        (δ^paperMultiLineWordWeightDot w.1 • paperMultiLinePureWordEvalDot B F w.1 u) := by
  have hu' : u∈Metric.closedBall p D.body.radius :=
    (show dist u p≤D.radius from hu).trans D.leBody
  have ht' : δ*t∈Metric.closedBall (0:ℝ) D.body.radius :=
    (show dist (δ*t) 0≤D.radius from paperMultiLineScaleTime_closedBall_dot δ t D.radius hδ ht).trans D.leBody
  have hExp := D.body.exactExpansion u (δ*t) hu' ht'
  rw [hExp]
  let v (w : PaperMultiLineSelectedWordDot D) :=
    δ^paperMultiLineWordWeightDot w.1 • paperMultiLinePureWordEvalDot B F w.1 u
  have hList (L : List (((X×ℝ)→ℝ)×ℕ)) (hL : ∀ a∈L,a∈D.body.terms) :
      δ • (L.map (fun a => a.1 (u,δ*t) • ((δ*t)^a.2 • ordinaryTaylorCoeffDot (F u) a.2))).sum =
      ∑ w : PaperMultiLineSelectedWordDot D,
        (L.map (fun a => paperMultiLineBodyTermCoeffDot D a w ((u,δ),t))).sum • v w := by
    induction L with
    | nil => simp
    | cons a L ih =>
        change δ • (a.1 (u,δ*t) • ((δ*t)^a.2 • ordinaryTaylorCoeffDot (F u) a.2)+
          (L.map (fun b => b.1 (u,δ*t) • ((δ*t)^b.2 • ordinaryTaylorCoeffDot (F u) b.2))).sum)=
          ∑ w : PaperMultiLineSelectedWordDot D,
            (paperMultiLineBodyTermCoeffDot D a w ((u,δ),t)+
              (L.map (fun b => paperMultiLineBodyTermCoeffDot D b w ((u,δ),t))).sum) • v w
        rw [smul_add,paperMultiLineBodyTermCoeff_exact_dot D a (hL a List.mem_cons_self) u δ t hu,
          ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))]
        simp only [add_smul,Finset.sum_add_distrib,v]
  exact hList D.body.terms (fun _ ha => ha)

/-- Literal interface to the existing true scaled Lie-word/frame
receiver: put the second physical scale equal to 1 and keep every
original first degree, with no reindexing or replacement of words. -/
theorem paperMultiLineBodyScalarCoeff_graded_exact_dot
    {E : Type*} [PaperMultiLineRealLieSpaceDot E]
    {B : E→L[ℝ] E→L[ℝ] E} {F : X→ℝ→E} {p : X} (D : PaperMultiLineLocalAnalyticDataDot B F p)
    (u : X) (δ t : ℝ) (hu : u∈Metric.closedBall p D.radius)
    (hδ : δ∈Set.Icc (0:ℝ) 1) (ht : t∈Metric.closedBall (0:ℝ) D.radius) :
    δ • F u (δ*t)=
      ∑ w : PaperMultiLineSelectedWordDot D,paperMultiLineBodyScalarCoeffDot D w ((u,δ),t) •
        gradedScaledWordDot
          (fun i : PaperMultiLineSelectedWordDot D => paperMultiLinePureWordEvalDot B F i.1 u)
          (fun i : PaperMultiLineSelectedWordDot D => (paperMultiLineWordWeightDot i.1,0)) δ 1 w := by
  simpa only [gradedScaledWordDot,gradedWordWeightDot,pow_zero,mul_one] using
    paperMultiLineBodyScalarCoeff_exact_dot D u δ t hu hδ ht

#print axioms paperMultiLineScaleTime_closedBall_dot
#print axioms paperMultiLineBodyTermCoeff_analyticAt_dot
#print axioms paperMultiFiniteListScalarAnalyticSum_dot
#print axioms paperMultiLineBodyScalarCoeff_analyticAt_dot
#print axioms paperMultiLineBodyTermCoeff_exact_dot
#print axioms paperMultiLineBodyScalarCoeff_exact_dot
#print axioms paperMultiLineBodyScalarCoeff_graded_exact_dot

end Wigner.SupplementPV.AnalyticGerms
