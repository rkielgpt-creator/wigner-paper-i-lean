module
public import WignerSupplementMultivariateSteinStreetConvergentArrayDot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open Filter
open scoped BigOperators Topology Classical

def paperMultiTimePointDot {s n : ℕ} (x : Fin (s+n)→ℝ) :
    Fin s→ℝ := fun i => x (Fin.castAdd n i)

def paperMultiParameterPointDot {s n : ℕ} (x : Fin (s+n)→ℝ) :
    Fin n→ℝ := fun i => x (Fin.natAdd s i)

theorem paperMultiMonomial_join_dot {s n : ℕ} (a : PaperMultiExponentDot s)
    (b : PaperMultiExponentDot n) (x : Fin (s+n)→ℝ) :
    paperMultiMonomialDot (paperMultiJoinExpDot a b) x =
      paperMultiMonomialDot a (paperMultiTimePointDot x)*
        paperMultiMonomialDot b (paperMultiParameterPointDot x) := by
  unfold paperMultiMonomialDot
  rw [Fin.prod_univ_add]
  simp only [paperMultiJoinExpDot,Fin.append_left,Fin.append_right,
    paperMultiTimePointDot,paperMultiParameterPointDot]

/-- The convergent coefficient monomial lift evaluates to the literal
time monomial multiplying the actual parameter analytic function.
Zero-extension is handled by its exact support, not by rearranging a
conditionally convergent series. -/
theorem paperMultiDegreeLift_eval_dot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot n m→ℝ) (x : Fin (s+n)→ℝ) :
    paperMultiVectorEvalDot (paperMultiDegreeLiftDot a f) x =
      paperMultiMonomialDot a (paperMultiTimePointDot x) •
        paperMultiVectorEvalDot f (paperMultiParameterPointDot x) := by
  classical
  funext j
  let e := paperMultiJoinExpDot (n:=n) a
  let G (u : PaperMultiExponentDot (s+n)) :=
    paperMultiDegreeLiftDot a f (u,j)*paperMultiMonomialDot u x
  have he : Function.Injective e := by
    intro b c h
    have h' := congrArg (paperMultiParameterExpDot (s:=s) (n:=n)) h
    simpa only [e,paperMultiParameterExp_join_dot] using h'
  have hSupp : Function.support G⊆Set.range e := by
    intro u hu
    have hTime : paperMultiTimeExpDot u=a := by
      by_contra h
      apply hu
      change paperMultiDegreeLiftDot a f (u,j)*paperMultiMonomialDot u x=0
      rw [paperMultiDegreeLift_off_dot a f (u,j) h,zero_mul]
    refine ⟨paperMultiParameterExpDot u,?_⟩
    change paperMultiJoinExpDot a (paperMultiParameterExpDot u)=u
    rw [← hTime,paperMultiJoin_split_dot]
  change (∑' u,G u)=paperMultiMonomialDot a (paperMultiTimePointDot x)*
    (∑' b : PaperMultiExponentDot n,f (b,j)*paperMultiMonomialDot b (paperMultiParameterPointDot x))
  calc
    _ = ∑' b : PaperMultiExponentDot n,G (e b) := (he.tsum_eq hSupp).symm
    _ = ∑' b : PaperMultiExponentDot n,paperMultiMonomialDot a (paperMultiTimePointDot x)*
        (f (b,j)*paperMultiMonomialDot b (paperMultiParameterPointDot x)) := by
      apply tsum_congr
      intro b
      change paperMultiDegreeLiftDot a f (paperMultiJoinExpDot a b,j)*
        paperMultiMonomialDot (paperMultiJoinExpDot a b) x=_
      rw [show (paperMultiJoinExpDot a b,j)=paperMultiDegreePositionDot a (b,j) from rfl,
        paperMultiDegreeLift_position_dot,paperMultiMonomial_join_dot]
      ring
    _ = _ := tsum_mul_left

theorem paperMultiIndexedCombination_convergent_dot {I : Type*} {n m : ℕ}
    (f : I→PaperMultiTermDot n m→ℝ) (hf : ∀ i,paperMultiConvergentArrayDot (f i))
    (L : List ((PaperMultiExponentDot n→ℝ)×I))
    (hL : ∀ p∈L,paperMultiConvergentScalarDot p.1) :
    paperMultiConvergentArrayDot (paperMultiIndexedCombinationEvalDot f L) := by
  induction L with
  | nil => exact paperMultiConvergentArray_zero_dot
  | cons p L ih =>
      change paperMultiConvergentArrayDot
        (paperMultiCauchyCoeffDot p.1 (f p.2)+paperMultiIndexedCombinationEvalDot f L)
      exact paperMultiConvergentArray_add_dot
        (paperMultiCauchyCoeff_convergent_dot p.1 (f p.2)
          (hL p List.mem_cons_self) (hf p.2))
        (ih (fun q hq => hL q (List.mem_cons_of_mem _ hq)))

theorem paperMultiIndexedCombination_eval_germ_dot {I : Type*} {n m : ℕ}
    (f : I→PaperMultiTermDot n m→ℝ) (hf : ∀ i,paperMultiConvergentArrayDot (f i))
    (L : List ((PaperMultiExponentDot n→ℝ)×I)) (hL : ∀ p∈L,paperMultiConvergentScalarDot p.1) :
    paperMultiVectorEvalDot (paperMultiIndexedCombinationEvalDot f L)=ᶠ[𝓝 0]
      (fun x => (L.map (fun p => paperMultiScalarEvalDot p.1 x • paperMultiVectorEvalDot (f p.2) x)).sum) := by
  induction L with
  | nil =>
      apply Filter.Eventually.of_forall
      intro x
      funext j
      change (∑' u : PaperMultiExponentDot n,(0:ℝ)*paperMultiMonomialDot u x)=0
      simp only [zero_mul,tsum_zero]
  | cons p L ih =>
      have hp := hL p List.mem_cons_self
      have hTail (q) (hq : q∈L) := hL q (List.mem_cons_of_mem _ hq)
      have hA := paperMultiCauchyCoeff_convergent_dot p.1 (f p.2) hp (hf p.2)
      have hB := paperMultiIndexedCombination_convergent_dot f hf L hTail
      have hAdd := paperMultiVectorEval_add_germ_dot hA hB
      have hMul := paperMultiCauchyCoeff_eval_germ_dot p.1 (f p.2) hp (hf p.2)
      filter_upwards [hAdd,hMul,ih hTail] with x hx hy hz
      change paperMultiVectorEvalDot
        (paperMultiCauchyCoeffDot p.1 (f p.2)+paperMultiIndexedCombinationEvalDot f L) x =
        paperMultiScalarEvalDot p.1 x • paperMultiVectorEvalDot (f p.2) x+
          (L.map (fun q => paperMultiScalarEvalDot q.1 x • paperMultiVectorEvalDot (f q.2) x)).sum
      rw [hx,hy,hz]

theorem paperMultiFiniteIndexed_germ_congr_dot {I A E V : Type*}
    [TopologicalSpace E] [AddMonoid V] [SMul ℝ V]
    (x₀ : E) (L : List (A×I)) (c : A→E→ℝ) (f g : I→E→V)
    (h : ∀ i,f i=ᶠ[𝓝 x₀]g i) :
    (fun x => (L.map (fun p => c p.1 x • f p.2 x)).sum)=ᶠ[𝓝 x₀]
      (fun x => (L.map (fun p => c p.1 x • g p.2 x)).sum) := by
  induction L with
  | nil => exact Filter.EventuallyEq.rfl
  | cons p L ih =>
      filter_upwards [h p.2,ih] with x hx hy
      change c p.1 x • f p.2 x+(L.map (fun q => c q.1 x • f q.2 x)).sum=
        c p.1 x • g p.2 x+(L.map (fun q => c q.1 x • g q.2 x)).sum
      rw [hx,hy]

/-- Analytic-germ version of the finite original degree-filtered theorem
(Stein–Street §9.2): the original vectors are actual analytic functions
of finitely many real parameter coordinates, and all displayed local
scalar coefficients are themselves analytic. No PID assumption. -/
theorem paperMultiAnalyticDegreeFiltered_finite_original_dot {I : Type*} {s n m : ℕ}
    (d : I→PaperMultiExponentDot s) (f : I→(Fin n→ℝ)→(Fin m→ℝ))
    (hf : ∀ i,AnalyticAt ℝ (f i) 0) :
    ∃ T : Finset I,∀ i,∃ L : List ((PaperMultiExponentDot n→ℝ)×I),
      (∀ p∈L,AnalyticAt ℝ (paperMultiScalarEvalDot p.1) 0 ∧ p.2∈T ∧ d p.2≤d i) ∧
      f i=ᶠ[𝓝 0] (fun x => (L.map (fun p => paperMultiScalarEvalDot p.1 x • f p.2 x)).sum) := by
  classical
  let hExist (i : I) := paperMultiAnalyticAt_vector_coeff_exists_dot (f i) (hf i)
  let F (i : I) := Classical.choose (hExist i)
  have hF (i : I) := Classical.choose_spec (hExist i)
  have hConv (i : I) : paperMultiConvergentArrayDot (F i) := (hF i).1
  obtain ⟨T,hT⟩ := paperMultiDegreeFiltered_finite_original_dot d F hConv
  refine ⟨T,?_⟩
  intro i
  obtain ⟨L,hL,hEq⟩ := hT i
  have hEval := paperMultiIndexedCombination_eval_germ_dot F hConv L (fun p hp => (hL p hp).1)
  rw [hEq] at hEval
  have hRep := paperMultiFiniteIndexed_germ_congr_dot
    (0:(Fin n→ℝ)) L paperMultiScalarEvalDot (fun j => paperMultiVectorEvalDot (F j)) f
      (fun j => (hF j).2.symm)
  refine ⟨L,fun p hp => ⟨paperMultiScalarEval_analyticAt_dot p.1 (hL p hp).1,
    (hL p hp).2⟩,?_⟩
  exact (hF i).2.trans (hEval.trans hRep)

/-- Genuine actual analytic joint germ expansion (Stein–Street §9.1)
through its own finite original time coefficient-array slices. The next
ordinary derivative identity identifies these slice functions with the
literal time Taylor coefficients, rather than new analytic replacements. -/
theorem paperMultiAnalyticJoint_finite_original_slice_expansion_dot {s n m : ℕ}
    (f : (Fin (s+n)→ℝ)→(Fin m→ℝ)) (hf : AnalyticAt ℝ f 0) :
    ∃ a : PaperMultiTermDot (s+n) m→ℝ,
      paperMultiConvergentArrayDot a ∧ f=ᶠ[𝓝 0]paperMultiVectorEvalDot a ∧
      (∀ u : PaperMultiExponentDot s,
        AnalyticAt ℝ (paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot u a)) 0) ∧
      ∃ L : List ((PaperMultiExponentDot (s+n)→ℝ)×PaperMultiExponentDot s),
        (∀ p∈L,AnalyticAt ℝ (paperMultiScalarEvalDot p.1) 0) ∧
        f=ᶠ[𝓝 0] (fun x => (L.map (fun p => paperMultiScalarEvalDot p.1 x •
          (paperMultiMonomialDot p.2 (paperMultiTimePointDot x) •
            paperMultiVectorEvalDot (paperMultiTimeSliceArrayDot p.2 a)
              (paperMultiParameterPointDot x)))).sum) := by
  obtain ⟨a,ha,hEq⟩ := paperMultiAnalyticAt_vector_coeff_exists_dot f hf
  obtain ⟨L,hL,hOut⟩ := paperMultiJointArray_finite_original_time_expansion_dot (s:=s) (n:=n) a ha
  let F (u : PaperMultiExponentDot s) := paperMultiDegreeLiftDot u (paperMultiTimeSliceArrayDot u a)
  have hF (u : PaperMultiExponentDot s) : paperMultiConvergentArrayDot (F u) :=
    paperMultiDegreeLift_convergent_dot _ _ (paperMultiDegreeSlice_convergent_dot u a ha)
  have hEval := paperMultiIndexedCombination_eval_germ_dot F hF L hL
  change paperMultiVectorEvalDot (paperMultiIndexedCombinationEvalDot F L)=ᶠ[𝓝 0] _ at hEval
  rw [show paperMultiIndexedCombinationEvalDot F L=a from hOut] at hEval
  refine ⟨a,ha,hEq,fun u => paperMultiVectorEval_analyticAt_dot _
    (paperMultiDegreeSlice_convergent_dot u a ha),L,
    fun p hp => paperMultiScalarEval_analyticAt_dot p.1 (hL p hp),?_⟩
  apply hEq.trans
  apply hEval.trans
  apply Filter.Eventually.of_forall
  intro x
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  rw [show paperMultiVectorEvalDot (F p.2) x=_
    from paperMultiDegreeLift_eval_dot p.2 (paperMultiTimeSliceArrayDot p.2 a) x]

#print axioms paperMultiMonomial_join_dot
#print axioms paperMultiDegreeLift_eval_dot
#print axioms paperMultiIndexedCombination_convergent_dot
#print axioms paperMultiIndexedCombination_eval_germ_dot
#print axioms paperMultiFiniteIndexed_germ_congr_dot
#print axioms paperMultiAnalyticDegreeFiltered_finite_original_dot
#print axioms paperMultiAnalyticJoint_finite_original_slice_expansion_dot

end Wigner.SupplementPV.AnalyticGerms
