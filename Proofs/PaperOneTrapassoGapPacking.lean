module
public import PaperOneTrapassoStoppingComparable
public import PaperOneTrapassoOverlap
public import Mathlib.Data.Finset.Max
public import Mathlib.MeasureTheory.Integral.Bochner.Set

@[expose] public section

/-!
# Literal equal-length cell gap packing

Trapasso arXiv:2612.40076v1 Lemma 4.2(3). Finite disjoint intervals
of equal length t with starts in a half-open window have the exact
integer packing bound. This proves multiplicity ≤9 for half-open
nonuples and at most four discarded cells at each gap boundary.
Combining the actual nonuple curvature lower bounds with the
finite overlap integral theorem yields the literal 36 constant.
No existence of a stopping partition is asserted here.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

/-- Finite interval packing by the actual Lebesgue lengths. -/
theorem equal_cell_count_real_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {t A B : ℝ} (ht : 0<t) (hAB : A≤B)
    (hdis : (↑S : Set ι).PairwiseDisjoint (fun i => Ico (a i) (a i+t)))
    (hStart : ∀ i∈S,A≤a i ∧ a i≤B) :
    (S.card:ℝ)*t≤B+t-A := by
  have hsub : (⋃ i∈S,Ico (a i) (a i+t))⊆Ico A (B+t) := by
    intro x hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    obtain ⟨hi,hx⟩ := mem_iUnion.mp hx
    exact ⟨(hStart i hi).1.trans hx.1,by linarith [hx.2,(hStart i hi).2]⟩
  have hUnion : (volume : Measure ℝ).real (⋃ i∈S,Ico (a i) (a i+t))=(S.card:ℝ)*t := by
    rw [measureReal_biUnion_finset hdis (fun _ _ => measurableSet_Ico)
      (fun _ _ => by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)]
    have hEq : ∑ i∈S,(volume : Measure ℝ).real (Ico (a i) (a i+t))=∑ i∈S,t := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Real.volume_real_Ico_of_le (by linarith : a i≤a i+t)]
      ring
    rw [hEq,Finset.sum_const,nsmul_eq_mul]
  have h := measureReal_mono (μ:=(volume : Measure ℝ)) hsub
    (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top)
  rw [hUnion,Real.volume_real_Ico_of_le (by linarith : A≤B+t)] at h
  exact h

/-- Sharp integer count with a strict left boundary. -/
theorem equal_cell_count_Ioc_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {t A B : ℝ} (ht : 0<t) (k : ℕ) (hWidth : B-A=(k:ℝ)*t)
    (hdis : (↑S : Set ι).PairwiseDisjoint (fun i => Ico (a i) (a i+t)))
    (hStart : ∀ i∈S,a i∈Ioc A B) :
    S.card≤k := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image S a hS
    have h := equal_cell_count_real_dot S a ht (hStart j hj).2 hdis
      (fun i hi => ⟨hmin i hi,(hStart i hi).2⟩)
    have hlt : (S.card:ℝ)*t<((k:ℝ)+1)*t := by
      linarith [h,(hStart j hj).1,hWidth]
    have hcard : (S.card:ℝ)<(k:ℝ)+1 := (lt_of_mul_lt_mul_right hlt ht.le)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hcard)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- Sharp integer count with a strict right boundary. -/
theorem equal_cell_count_Ico_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {t A B : ℝ} (ht : 0<t) (k : ℕ) (hWidth : B-A=(k:ℝ)*t)
    (hdis : (↑S : Set ι).PairwiseDisjoint (fun i => Ico (a i) (a i+t)))
    (hStart : ∀ i∈S,a i∈Ico A B) :
    S.card≤k := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S a hS
    have h := equal_cell_count_real_dot S a ht (hStart j hj).1 hdis
      (fun i hi => ⟨(hStart i hi).1,hmax i hi⟩)
    have hlt : (S.card:ℝ)*t<((k:ℝ)+1)*t := by
      linarith [h,(hStart j hj).2,hWidth]
    have hcard : (S.card:ℝ)<(k:ℝ)+1 := (lt_of_mul_lt_mul_right hlt ht.le)
    exact Nat.lt_succ_iff.mp (by exact_mod_cast hcard)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hS]

/-- A half-open nonuple agrees with the closed nonuple a.e. and
has exact pointwise overlap at most nine on equal disjoint cells. -/
def cellNonupleHalfOpenDot (a t : ℝ) : Set ℝ := Ico (a-4*t) (a+5*t)

theorem cellNonuple_halfopen_integral_dot (a t : ℝ) (κ : ℝ→ℝ) :
    (∫ q in cellNonupleDot a (a+t),κ q) =
      ∫ q in cellNonupleHalfOpenDot a t,κ q := by
  unfold cellNonupleDot cellNonupleHalfOpenDot
  rw [show a+t-a=t by ring,show a+t+4*t=a+5*t by ring,integral_Icc_eq_integral_Ico]

theorem equal_cell_nonuple_overlap_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {t : ℝ} (ht : 0<t)
    (hdis : (↑S : Set ι).PairwiseDisjoint (fun i => Ico (a i) (a i+t))) (x : ℝ) :
    (S.filter (fun i => x∈cellNonupleHalfOpenDot (a i) t)).card≤9 := by
  let T := S.filter (fun i => x∈cellNonupleHalfOpenDot (a i) t)
  have hsub : ∀ i∈T,i∈S := fun i hi => (Finset.mem_filter.mp hi).1
  have hD : (↑T : Set ι).PairwiseDisjoint (fun i => Ico (a i) (a i+t)) :=
    fun i hi j hj hne => hdis (hsub i hi) (hsub j hj) hne
  change T.card≤9
  apply equal_cell_count_Ioc_dot T a ht 9 (A:=x-5*t) (B:=x+4*t)
    (by ring) hD
  intro i hi
  have hh := (Finset.mem_filter.mp hi).2
  change a i-4*t≤x ∧ x<a i+5*t at hh
  exact ⟨by linarith [hh.2],by linarith [hh.1]⟩

/-- Actual finite gap curvature lower bound. This is the literal
Lemma 4.2(3) with constant 36, not a weaker uncontrolled harmonic
summation premise. The nonuple lower masses are obtained from
actual parent violations by the preceding geometry module. -/
theorem finite_equal_cell_gap_mass_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {t A B : ℝ} (ht : 0<t)
    (hdis : (↑S : Set ι).PairwiseDisjoint (fun i => Ico (a i) (a i+t)))
    (hInside : ∀ i∈S,A≤a i ∧ a i+t≤B)
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ x,0≤κ x)
    (hBad : ∀ i∈S,1<4*t^2*(∫ q in cellNonupleDot (a i) (a i+t),κ q)) :
    ((S.card:ℝ)+1)/36≤1+t^2*(∫ q in Icc A B,κ q) := by
  classical
  let L := S.filter (fun i => a i<A+4*t)
  let R := S.filter (fun i => B-5*t<a i)
  let T := S.filter (fun i => A+4*t≤a i ∧ a i≤B-5*t)
  have hLS : ∀ i∈L,i∈S := fun i hi => (Finset.mem_filter.mp hi).1
  have hRS : ∀ i∈R,i∈S := fun i hi => (Finset.mem_filter.mp hi).1
  have hTS : ∀ i∈T,i∈S := fun i hi => (Finset.mem_filter.mp hi).1
  have restrictDis (F : Finset ι) (hF : ∀ i∈F,i∈S) :
      (↑F : Set ι).PairwiseDisjoint (fun i => Ico (a i) (a i+t)) :=
    fun i hi j hj hne => hdis (hF i hi) (hF j hj) hne
  have hLcard : L.card≤4 := by
    apply equal_cell_count_Ico_dot L a ht 4 (A:=A) (B:=A+4*t)
      (by ring) (restrictDis L hLS)
    intro i hi
    exact ⟨(hInside i (hLS i hi)).1,(Finset.mem_filter.mp hi).2⟩
  have hRcard : R.card≤4 := by
    apply equal_cell_count_Ioc_dot R a ht 4 (A:=B-5*t) (B:=B-t)
      (by ring) (restrictDis R hRS)
    intro i hi
    exact ⟨(Finset.mem_filter.mp hi).2,by linarith [(hInside i (hRS i hi)).2]⟩
  have hCover : S⊆L∪R∪T := by
    intro i hi
    by_cases hl : a i<A+4*t
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hi,hl⟩))))
    · by_cases hr : B-5*t<a i
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,hr⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hi,le_of_not_gt hl,le_of_not_gt hr⟩))
  have hk : S.card≤T.card+8 := by
    calc
      _ ≤ (L∪R∪T).card := Finset.card_le_card hCover
      _ ≤ (L∪R).card+T.card := Finset.card_union_le (L∪R) T
      _ ≤ (L.card+R.card)+T.card := Nat.add_le_add_right (Finset.card_union_le L R) _
      _ ≤ _ := by omega
  let U : ι→Set ℝ := fun i => cellNonupleHalfOpenDot (a i) t
  let G : Set ℝ := Icc A B
  let e := G.indicator κ
  have hG : MeasurableSet G := measurableSet_Icc
  have he : Integrable e := (integrable_indicator_iff hG).2 hκ.integrableOn_Icc
  have he0 (q : ℝ) : 0≤e q := by
    by_cases hq : q∈G
    · simpa only [e,Set.indicator_of_mem hq] using hκ0 q
    · simp [e,Set.indicator_of_notMem hq]
  have hU (i : ι) (_hi : i∈T) : MeasurableSet (U i) := measurableSet_Ico
  have hUG (i : ι) (hi : i∈T) : U i⊆G := by
    have hin := (Finset.mem_filter.mp hi).2
    intro x hx
    change a i-4*t≤x ∧ x<a i+5*t at hx
    exact ⟨by linarith [hin.1,hx.1],by linarith [hin.2,hx.2]⟩
  have hO (q : ℝ) : (T.filter (fun i => q∈U i)).card≤9 :=
    equal_cell_nonuple_overlap_dot T a ht (restrictDis T hTS) q
  have hEnergy := finite_overlap_energy_dot volume T U 9 hU hO e he he0
  have hEq : ∀ i∈T, (∫ q in U i,e q) = ∫ q in U i,κ q := by
    intro i hi
    apply setIntegral_congr_fun (hU i hi)
    intro q hq
    exact Set.indicator_of_mem (hUG i hi hq) _
  have hSumMass : ∑ i∈T,(∫ q in U i,κ q)≤9*(∫ q in G,κ q) := by
    calc
      _ = ∑ i∈T,(∫ q in U i,e q) := Finset.sum_congr rfl (fun i hi => (hEq i hi).symm)
      _ ≤ _ := by
        simpa [e,integral_indicator hG] using hEnergy
  have hLow : (T.card:ℝ)≤4*t^2*(∑ i∈T,∫ q in U i,κ q) := by
    calc
      _ = ∑ i∈T,(1:ℝ) := by simp
      _ ≤ ∑ i∈T,4*t^2*(∫ q in U i,κ q) := by
        apply Finset.sum_le_sum
        intro i hi
        have hb := hBad i (hTS i hi)
        rw [cellNonuple_halfopen_integral_dot] at hb
        exact hb.le
      _ = _ := (Finset.mul_sum ..).symm
  have hHigh := mul_le_mul_of_nonneg_left hSumMass (show 0≤4*t^2 by positivity)
  have hkR : (S.card:ℝ)≤(T.card:ℝ)+8 := by exact_mod_cast hk
  change ((S.card:ℝ)+1)/36≤1+t^2*(∫ q in G,κ q)
  nlinarith [hHigh,hLow,hkR]

#print axioms equal_cell_count_real_dot
#print axioms equal_cell_count_Ioc_dot
#print axioms equal_cell_count_Ico_dot
#print axioms cellNonuple_halfopen_integral_dot
#print axioms equal_cell_nonuple_overlap_dot
#print axioms finite_equal_cell_gap_mass_dot
end Wigner.PaperOneTrapasso
