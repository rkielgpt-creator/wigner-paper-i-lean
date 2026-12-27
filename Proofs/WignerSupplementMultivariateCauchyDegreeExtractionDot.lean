module
public import WignerSupplementMultivariateDegreeSlicesL1Dot

@[expose] public section

namespace Wigner.SupplementPV.AnalyticGerms

open scoped BigOperators Classical

theorem paperMultiJoin_sub_dot {s n : ℕ} (a c : PaperMultiExponentDot s)
    (b d : PaperMultiExponentDot n) :
    paperMultiJoinExpDot a b-paperMultiJoinExpDot c d=paperMultiJoinExpDot (a-c) (b-d) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · simp only [Pi.sub_apply,paperMultiJoinExpDot,Fin.append_left]
  · simp only [Pi.sub_apply,paperMultiJoinExpDot,Fin.append_right]

theorem paperMultiTimeExp_sub_dot {s n : ℕ} (a c : PaperMultiExponentDot (s+n)) :
    paperMultiTimeExpDot (a-c)=paperMultiTimeExpDot a-paperMultiTimeExpDot c := rfl

theorem paperMultiParameterExp_sub_dot {s n : ℕ} (a c : PaperMultiExponentDot (s+n)) :
    paperMultiParameterExpDot (a-c)=paperMultiParameterExpDot a-paperMultiParameterExpDot c := rfl

theorem paperMultiJoin_le_dot {s n : ℕ} (a c : PaperMultiExponentDot s)
    (b d : PaperMultiExponentDot n) : paperMultiJoinExpDot a b≤paperMultiJoinExpDot c d ↔
    a≤c ∧ b≤d := by
  constructor
  · intro h
    exact ⟨fun i => by simpa only [paperMultiJoinExpDot,Fin.append_left] using h (Fin.castAdd n i),
      fun i => by simpa only [paperMultiJoinExpDot,Fin.append_right] using h (Fin.natAdd s i)⟩
  · rintro ⟨ha,hb⟩ i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [paperMultiJoinExpDot,Fin.append_left] using ha j
    · simpa only [paperMultiJoinExpDot,Fin.append_right] using hb j

theorem paperMultiDegreeSlice_lift_dot {s n m : ℕ} (a : PaperMultiExponentDot s)
    (f : PaperMultiTermDot n m→ℝ) :
    paperMultiTimeSliceArrayDot a (paperMultiDegreeLiftDot a f)=f := by
  funext k
  exact paperMultiDegreeLift_position_dot a f k

/-- Exact extraction of one full time multi-degree from an ordinary
Cauchy product of a scalar joint array and a monomial-lifted parameter
vector. Terms with generator degree not coordinatewise below the target
degree vanish. This is a finite coefficient equality, with no invocation
of formal series division. -/
theorem paperMultiDegreeSlice_cauchy_lift_dot {s n m : ℕ}
    (a b : PaperMultiExponentDot s) (A : PaperMultiExponentDot (s+n)→ℝ)
    (f : PaperMultiTermDot n m→ℝ) :
    paperMultiTimeSliceArrayDot b (paperMultiCauchyCoeffDot A (paperMultiDegreeLiftDot a f))=
      if a≤b then paperMultiCauchyCoeffDot (fun u => A (paperMultiJoinExpDot (b-a) u)) f else 0 := by
  classical
  by_cases hab : a≤b
  · rw [ite_eq_left hab]
    funext k
    let e := paperMultiJoinExpDot (n:=n) (b-a)
    let big := paperMultiDownsetDot (paperMultiJoinExpDot b k.1)
    let small := paperMultiDownsetDot k.1
    let G (u : PaperMultiExponentDot (s+n)) :=
      A u*paperMultiDegreeLiftDot a f (paperMultiJoinExpDot b k.1-u,k.2)
    have he : Function.Injective e := by
      intro u v huv
      have hh := congrArg (paperMultiParameterExpDot (s:=s) (n:=n)) huv
      simpa only [e,paperMultiParameterExp_join_dot] using hh
    have ht : b-a≤b := fun i => Nat.sub_le _ _
    have hSub : small.image e⊆big := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
      apply (paperMultiDownset_mem_dot _ _).2
      exact (paperMultiJoin_le_dot _ _ _ _).2 ⟨ht,(paperMultiDownset_mem_dot _ _).1 hv⟩
    have hZero (u) (hu : u∈big) (hu' : u∉small.image e) : G u=0 := by
      have hU : u≤paperMultiJoinExpDot b k.1 := (paperMultiDownset_mem_dot _ _).1 hu
      have hS := (paperMultiJoin_le_dot (paperMultiTimeExpDot u) b
        (paperMultiParameterExpDot u) k.1).1
        ((paperMultiJoin_split_dot u).symm ▸ hU)
      have hne : paperMultiTimeExpDot (paperMultiJoinExpDot b k.1-u)≠a := by
        intro h
        rw [paperMultiTimeExp_sub_dot,paperMultiTimeExp_join_dot] at h
        have hTime : paperMultiTimeExpDot u=b-a := by
          funext i
          have h₁ := congrFun h i
          have h₂ : paperMultiTimeExpDot u i ≤ b i := hS.1 i
          change b i-paperMultiTimeExpDot u i=a i at h₁
          change paperMultiTimeExpDot u i=b i-a i
          simpa only [h₁] using (Nat.sub_sub_self h₂).symm
        apply hu'
        refine Finset.mem_image.mpr ⟨paperMultiParameterExpDot u,
          (paperMultiDownset_mem_dot _ _).2 hS.2,?_⟩
        change paperMultiJoinExpDot (b-a) (paperMultiParameterExpDot u)=u
        rw [← hTime,paperMultiJoin_split_dot]
      change A u*paperMultiDegreeLiftDot a f (paperMultiJoinExpDot b k.1-u,k.2)=0
      rw [paperMultiDegreeLift_off_dot a f _ hne,mul_zero]
    have hDouble : b-(b-a)=a := by
      funext i
      have h : a i ≤ b i := hab i
      change b i-(b i-a i)=a i
      exact Nat.sub_sub_self h
    change (∑ u∈big,G u) =
      ∑ v∈small,A (e v)*f (k.1-v,k.2)
    rw [← Finset.sum_subset hSub hZero, Finset.sum_image he.injOn]
    apply Finset.sum_congr rfl
    intro v hv
    change A (e v)*paperMultiDegreeLiftDot a f
      (paperMultiJoinExpDot b k.1-paperMultiJoinExpDot (b-a) v,k.2)=_
    rw [paperMultiJoin_sub_dot,hDouble]
    exact congrArg (fun z : ℝ => A (e v)*z)
      (paperMultiDegreeLift_position_dot a f (k.1-v,k.2))
  · rw [ite_eq_right hab]
    funext k
    change (∑ u∈paperMultiDownsetDot (paperMultiJoinExpDot b k.1),
      A u*paperMultiDegreeLiftDot a f (paperMultiJoinExpDot b k.1-u,k.2))=0
    apply Finset.sum_eq_zero
    intro u hu
    have hne : paperMultiTimeExpDot (paperMultiJoinExpDot b k.1-u)≠a := by
      intro h
      rw [paperMultiTimeExp_sub_dot,paperMultiTimeExp_join_dot] at h
      apply hab
      intro i
      have hh := congrFun h i
      change b i-paperMultiTimeExpDot u i=a i at hh
      exact hh ▸ Nat.sub_le _ _
    rw [paperMultiDegreeLift_off_dot a f _ hne,mul_zero]

def paperMultiScalarDegreeSliceDot {s n : ℕ} (a : PaperMultiExponentDot s)
    (A : PaperMultiExponentDot (s+n)→ℝ) : PaperMultiExponentDot n→ℝ :=
  fun u => A (paperMultiJoinExpDot a u)

/-- Literal finite indexed original combinations in parameter coordinates. -/
noncomputable def paperMultiIndexedCombinationEvalDot {I : Type*} {n m : ℕ}
    (f : I→PaperMultiTermDot n m→ℝ) (L : List ((PaperMultiExponentDot n→ℝ)×I)) :
    PaperMultiTermDot n m→ℝ :=
  (L.map (fun p => paperMultiCauchyCoeffDot p.1 (f p.2))).sum

/-- Extract one degree from an arbitrary finite actual convergent
combination of monomial-lifted original vectors. Drop precisely the terms
whose full degree is not coordinatewise below the target. -/
theorem paperMultiCombination_degreeSlice_dot {I : Type*} {s n m : ℕ}
    (d : I→PaperMultiExponentDot s) (f : I→PaperMultiTermDot n m→ℝ)
    (T : Set I) (b : PaperMultiExponentDot s)
    (L : PaperMultiCombinationDot (s+n) m)
    (hL : ∀ p∈L,paperMultiConvergentScalarDot p.1 ∧
      ∃ i∈T,p.2=paperMultiDegreeLiftDot (d i) (f i)) :
    ∃ K : List ((PaperMultiExponentDot n→ℝ)×I),
      (∀ p∈K,paperMultiConvergentScalarDot p.1 ∧ p.2∈T ∧ d p.2≤b) ∧
      paperMultiIndexedCombinationEvalDot f K=
        paperMultiTimeSliceArrayDot b (paperMultiCombinationEvalDot L) := by
  induction L with
  | nil => exact ⟨[], by simp,rfl⟩
  | cons p L ih =>
      obtain ⟨hA,i,hi,hf⟩ := hL p List.mem_cons_self
      obtain ⟨K,hK,hEq⟩ := ih (fun q hq => hL q (List.mem_cons_of_mem _ hq))
      have hSlice :
          paperMultiTimeSliceArrayDot b (paperMultiCombinationEvalDot (p::L)) =
            paperMultiTimeSliceArrayDot b (paperMultiCauchyCoeffDot p.1 p.2) +
              paperMultiTimeSliceArrayDot b (paperMultiCombinationEvalDot L) := by
        rfl
      rw [hf,paperMultiDegreeSlice_cauchy_lift_dot] at hSlice
      by_cases hd : d i≤b
      · let A := paperMultiScalarDegreeSliceDot (b-d i) p.1
        refine ⟨(A,i)::K,?_,?_⟩
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact ⟨paperMultiScalarDegreeSlice_convergent_dot _ _ hA,hi,hd⟩
          · exact hK q hq
        · change paperMultiCauchyCoeffDot (fun u => p.1 (paperMultiJoinExpDot (b-d i) u))
            (f i)+paperMultiIndexedCombinationEvalDot f K=_
          rw [hEq,hSlice,ite_eq_left hd]
      · refine ⟨K,hK,?_⟩
        rw [hSlice,ite_eq_right hd,zero_add,hEq]

#print axioms paperMultiJoin_sub_dot
#print axioms paperMultiTimeExp_sub_dot
#print axioms paperMultiParameterExp_sub_dot
#print axioms paperMultiJoin_le_dot
#print axioms paperMultiDegreeSlice_lift_dot
#print axioms paperMultiDegreeSlice_cauchy_lift_dot
#print axioms paperMultiCombination_degreeSlice_dot

end Wigner.SupplementPV.AnalyticGerms
