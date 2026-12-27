module
public import WignerSupplementMultivariateActualDegreeFilteredGermDot
public import WignerSupplementMultivariateActualVectorTimeCoeffAnalyticDot
public import WignerSupplementActualRadialAdjointCoefficientDot

@[expose] public section

noncomputable section
namespace Wigner.SupplementPV.AnalyticGerms

open Filter Wigner.SupplementPV.AnalyticWordControlDot
open scoped Topology BigOperators Classical

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Only actual first-axis pure words, not a dummy second-axis generator.
The native pure word algebra supplies the exact additive bidegrees. -/
abbrev PaperMultiLinePureWordDot := {w : PureBigradedBracketWordDot // (pureWordDegreeDot w).2=0}

def paperMultiLinePureLeafDot (n : ℕ) : PaperMultiLinePureWordDot := ⟨.first n,rfl⟩

def paperMultiLinePureBracketDot (u v : PaperMultiLinePureWordDot) :
    PaperMultiLinePureWordDot := ⟨.bracket u.1 v.1,by
  change (pureWordDegreeDot u.1).2+(pureWordDegreeDot v.1).2=0
  simp only [u.2,v.2,add_zero]⟩

def paperMultiLineWordWeightDot (w : PaperMultiLinePureWordDot) : ℕ :=
  (pureWordDegreeDot w.1).1

def paperMultiLineWordDegreeDot (w : PaperMultiLinePureWordDot) : PaperMultiExponentDot 1 :=
  fun _ => paperMultiLineWordWeightDot w

theorem paperMultiPureWord_totalDegree_pos_dot (w : PureBigradedBracketWordDot) :
    0<(pureWordDegreeDot w).1+(pureWordDegreeDot w).2 := by
  induction w with
  | first n => change 0<n+1+0; omega
  | second n => change 0<0+(n+1); omega
  | bracket u v ihu ihv =>
      change 0<((pureWordDegreeDot u).1+(pureWordDegreeDot v).1)+
        ((pureWordDegreeDot u).2+(pureWordDegreeDot v).2)
      omega

theorem paperMultiLineWordWeight_pos_dot (w : PaperMultiLinePureWordDot) :
    0<paperMultiLineWordWeightDot w := by
  have h := paperMultiPureWord_totalDegree_pos_dot w.1
  simpa only [w.2,add_zero,paperMultiLineWordWeightDot] using h

theorem paperMultiLineWordWeight_leaf_dot (n : ℕ) :
    paperMultiLineWordWeightDot (paperMultiLinePureLeafDot n)=n+1 := rfl

theorem paperMultiLineWordWeight_bracket_dot (u v : PaperMultiLinePureWordDot) :
    paperMultiLineWordWeightDot (paperMultiLinePureBracketDot u v)=
      paperMultiLineWordWeightDot u+paperMultiLineWordWeightDot v := rfl

/-- The original pure generators are the actual ordinary velocity Taylor
coefficients, with physical degree n+1 because the scaled left body is
δ times the actual unscaled velocity at δt. -/
noncomputable def paperMultiLinePureWordEvalDot (B : E→L[ℝ] E→L[ℝ] E)
    (F : X→ℝ→E) (w : PaperMultiLinePureWordDot) (u : X) : E :=
  pureWordEvalDot (forgetContinuousBracketDot B)
    (fun k => ordinaryTaylorCoeffDot (F u) (k-1)) (fun _ => 0) w.1

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem paperMultiLinePureWordEval_leaf_dot (B : E→L[ℝ] E→L[ℝ] E)
    (F : X→ℝ→E) (n : ℕ) (u : X) :
    paperMultiLinePureWordEvalDot B F (paperMultiLinePureLeafDot n) u=ordinaryTaylorCoeffDot (F u) n := rfl

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem paperMultiLinePureWordEval_bracket_dot (B : E→L[ℝ] E→L[ℝ] E)
    (F : X→ℝ→E) (w v : PaperMultiLinePureWordDot) (u : X) :
    paperMultiLinePureWordEvalDot B F (paperMultiLinePureBracketDot w v) u=
      B (paperMultiLinePureWordEvalDot B F w u) (paperMultiLinePureWordEvalDot B F v u) := rfl

/-- Every original pure word function of the actual velocity derivatives
is analytic at the real parameter center, even if its value vanishes
or the true generated rank varies with the parameter. -/
theorem paperMultiLinePureWordEval_analyticAt_dot
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ E]
    (B : E→L[ℝ] E→L[ℝ] E) (F : X→ℝ→E) (p : X)
    (hF : AnalyticAt ℝ (fun q : X×ℝ => F q.1 q.2) (p,0))
    (w : PaperMultiLinePureWordDot) :
    AnalyticAt ℝ (paperMultiLinePureWordEvalDot B F w) p := by
  have h (v : PureBigradedBracketWordDot) :
      AnalyticAt ℝ (fun u => pureWordEvalDot (forgetContinuousBracketDot B)
        (fun k => ordinaryTaylorCoeffDot (F u) (k-1)) (fun _ => 0) v) p := by
    induction v with
    | first n =>
        change AnalyticAt ℝ (fun u => ordinaryTaylorCoeffDot (F u) n) p
        exact paperMultiActualParameterizedTimeCoeff_analyticAt_dot F p hF n
    | second n =>
        change AnalyticAt ℝ (fun _ : X => (0:E)) p
        exact analyticAt_const
    | bracket l r hl hr =>
        exact (B.analyticAt_bilinear
          (pureWordEvalDot (forgetContinuousBracketDot B)
            (fun k => ordinaryTaylorCoeffDot (F p) (k-1)) (fun _ => 0) l,
           pureWordEvalDot (forgetContinuousBracketDot B)
            (fun k => ordinaryTaylorCoeffDot (F p) (k-1)) (fun _ => 0) r)).comp₂ hl hr
  exact h w.1

/-- Sum the actual scalar coefficients of repeated original indices in a
finite analytic list representation. The result is indexed by original
word labels, not by arbitrary replacement vectors. -/
noncomputable def paperMultiIndexedAnalyticCoeffDot {I : Type*}
    (L : List ((X→ℝ)×I)) (w : I) (u : X) : ℝ := by
  classical
  exact (L.map (fun a => if a.2=w then a.1 u else 0)).sum

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem paperMultiIndexedAnalyticCoeff_cons_dot {I : Type*}
    (a : (X→ℝ)×I) (L : List ((X→ℝ)×I)) (w : I) (u : X) :
    paperMultiIndexedAnalyticCoeffDot (a::L) w u=
      (if a.2=w then a.1 u else 0)+paperMultiIndexedAnalyticCoeffDot L w u := rfl

theorem paperMultiIndexedAnalyticCoeff_analyticAt_dot {I : Type*}
    (L : List ((X→ℝ)×I)) (w : I) (p : X) (hL : ∀ a∈L,AnalyticAt ℝ a.1 p) :
    AnalyticAt ℝ (paperMultiIndexedAnalyticCoeffDot L w) p := by
  classical
  induction L with
  | nil =>
      change AnalyticAt ℝ (fun _ : X => (0:ℝ)) p
      exact analyticAt_const
  | cons a L ih =>
      have hHead : AnalyticAt ℝ (fun u : X => if a.2=w then a.1 u else 0) p := by
        by_cases h : a.2=w
        · simpa only [ite_eq_left h] using hL a List.mem_cons_self
        · simpa only [ite_eq_right h] using (analyticAt_const :
            AnalyticAt ℝ (fun _ : X => (0:ℝ)) p)
      exact hHead.add (ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)))

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem paperMultiIndexedAnalyticCoeff_zero_of_no_match_dot {I : Type*}
    (L : List ((X→ℝ)×I)) (w : I) (u : X) (hL : ∀ a∈L,a.2≠w) :
    paperMultiIndexedAnalyticCoeffDot L w u=0 := by
  classical
  induction L with
  | nil => rfl
  | cons a L ih =>
      rw [paperMultiIndexedAnalyticCoeff_cons_dot,ite_eq_right (hL a List.mem_cons_self),
        ih (fun b hb => hL b (List.mem_cons_of_mem _ hb)),zero_add]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
/-- Exact aggregation of a literal finite representation over the one
selected finite original family; missing indices have coefficient zero. -/
theorem paperMultiIndexedAnalyticCoeff_aggregate_dot {I : Type*}
    (T : Finset I) (L : List ((X→ℝ)×I)) (f : I→X→E)
    (u : X) (hL : ∀ a∈L,a.2∈T) :
    (L.map (fun a => a.1 u • f a.2 u)).sum =
      ∑ w : T,paperMultiIndexedAnalyticCoeffDot L w.1 u • f w.1 u := by
  classical
  induction L with
  | nil =>
      change 0=∑ w : T,(0:ℝ) • f w.1 u
      simp only [zero_smul,Finset.sum_const_zero]
  | cons a L ih =>
      let w₀ : T := ⟨a.2,hL a List.mem_cons_self⟩
      have hSingle : (∑ w : T,(if a.2=w.1 then a.1 u else 0) • f w.1 u)=a.1 u • f a.2 u := by
        rw [Finset.sum_eq_single_of_mem w₀ (Finset.mem_univ _)]
        · simp [w₀]
        · intro w _ hw
          have hn : a.2≠w.1 := fun h => hw (Subtype.ext h.symm)
          simp only [ite_eq_right hn,zero_smul]
      change a.1 u • f a.2 u+(L.map (fun b => b.1 u • f b.2 u)).sum =
        ∑ w : T,paperMultiIndexedAnalyticCoeffDot (a::L) w.1 u • f w.1 u
      rw [ih (fun b hb => hL b (List.mem_cons_of_mem _ hb))]
      simp only [paperMultiIndexedAnalyticCoeff_cons_dot,add_smul,Finset.sum_add_distrib,hSingle]

theorem paperMultiDegreeFiltered_aggregate_guard_dot {I : Type*} {s : ℕ}
    (d : I→PaperMultiExponentDot s) (f : I→X→E) (p : X)
    (D : PaperMultiDegreeFilteredAnalyticGermDot d f p) (i w : I) (u : X)
    (h : ¬d w≤d i) :
    paperMultiIndexedAnalyticCoeffDot (D.representation i) w u=0 :=
  paperMultiIndexedAnalyticCoeff_zero_of_no_match_dot _ _ _ (fun a ha he =>
    h (he ▸ (D.analyticDegree i a ha).2.2))

#print axioms paperMultiPureWord_totalDegree_pos_dot
#print axioms paperMultiLineWordWeight_pos_dot
#print axioms paperMultiLineWordWeight_leaf_dot
#print axioms paperMultiLineWordWeight_bracket_dot
#print axioms paperMultiLinePureWordEval_leaf_dot
#print axioms paperMultiLinePureWordEval_bracket_dot
#print axioms paperMultiLinePureWordEval_analyticAt_dot
#print axioms paperMultiIndexedAnalyticCoeff_cons_dot
#print axioms paperMultiIndexedAnalyticCoeff_analyticAt_dot
#print axioms paperMultiIndexedAnalyticCoeff_zero_of_no_match_dot
#print axioms paperMultiIndexedAnalyticCoeff_aggregate_dot
#print axioms paperMultiDegreeFiltered_aggregate_guard_dot

end Wigner.SupplementPV.AnalyticGerms
