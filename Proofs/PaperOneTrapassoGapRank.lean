module
public import PaperOneTrapassoLongRowWindow
public import PaperOneTrapassoHarmonicRank

@[expose] public section

/-!
# Literal curvature-gap reciprocal harmonic bound

The two possible orders of disjoint equal-length small stopping
cells around a fixed large cell are ranked by their actual left
endpoints (or reversed endpoints). All predecessor cells lie
inside the actual curvature gap. The verified-form finite gap
mass estimate then controls each true reciprocal denominator.
Summation uses the explicit finite harmonic quarter-root bound.
The coincident-cell family has at most one member. No assumed
rank-to-gap relation or nonphysical cell-count oracle.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def longGapReciprocalDot (a b c d t : ℝ) (κ : ℝ→ℝ) : ℝ :=
  1/(1+t^2*gapMassDot (pairLongGapDot a b c d) κ)

theorem longGapMass_nonneg_dot (a b c d : ℝ) (κ : ℝ→ℝ) (hκ0 : ∀ x,0≤κ x) :
    0≤gapMassDot (pairLongGapDot a b c d) κ := integral_nonneg hκ0

theorem longGapReciprocal_nonneg_le_one_dot (a b c d t : ℝ)
    (κ : ℝ→ℝ) (hκ0 : ∀ x,0≤κ x) :
    0≤longGapReciprocalDot a b c d t κ ∧ longGapReciprocalDot a b c d t κ≤1 := by
  have hDen : 1≤1+t^2*gapMassDot (pairLongGapDot a b c d) κ := by
    exact le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) (longGapMass_nonneg_dot a b c d κ hκ0))
  have hPos : 0<1+t^2*gapMassDot (pairLongGapDot a b c d) κ := lt_of_lt_of_le zero_lt_one hDen
  unfold longGapReciprocalDot
  exact ⟨by positivity,(div_le_iff₀ hPos).2 (by simpa only [one_mul] using hDen)⟩

/-- Distinct disjoint positive-length equal cells have different
starts. -/
theorem equalCell_starts_injOn_dot {ι : Type*} (S : Finset ι) (c : ι→ℝ)
    {t : ℝ} (ht : 0<t)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t))) :
    Set.InjOn c (↑S : Set ι) := by
  intro i hi j hj he
  by_contra hne
  have h := Set.disjoint_left.mp (hD hi hj hne)
  exact h ⟨le_rfl,by linarith⟩ ⟨he.symm.le,by linarith⟩

theorem equalCell_before_dot {ι : Type*} (S : Finset ι) (c : ι→ℝ)
    {t : ℝ} (ht : 0<t)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)))
    {i j : ι} (hi : i∈S) (hj : j∈S) (hij : c i<c j) :
    c i+t≤c j := by
  by_contra h
  have hne : i≠j := fun he => (lt_irrefl (c j)) (he ▸ hij)
  exact Set.disjoint_left.mp (hD hi hj hne)
    ⟨hij.le,lt_of_not_ge h⟩ ⟨le_rfl,by linarith⟩

theorem longGap_right_rank_bound_dot {ι : Type*} (S : Finset ι) (c : ι→ℝ)
    {a b t : ℝ} (ht : 0<t)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)))
    (hRight : ∀ i∈S,b≤c i)
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ x,0≤κ x)
    (hBad : ∀ i∈S,1<4*t^2*(∫ q in cellNonupleDot (c i) (c i+t),κ q))
    {j : ι} (hj : j∈S) :
    longGapReciprocalDot a b (c j) (c j+t) t κ≤
      36/((finiteRealRankDot S c j+1:ℕ):ℝ) := by
  let P := S.filter (fun i=>c i<c j)
  have hSub : ∀ i∈P,i∈S := fun i hi=>(Finset.mem_filter.mp hi).1
  have hDP : (↑P : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)) :=
    fun i hi k hk hne=>hD (hSub i hi) (hSub k hk) hne
  have hInside : ∀ i∈P,b≤c i ∧ c i+t≤c j := by
    intro i hi
    exact ⟨hRight i (hSub i hi),
      equalCell_before_dot S c ht hD (hSub i hi) hj (Finset.mem_filter.mp hi).2⟩
  have hGap := finite_equal_cell_gap_mass_dot P c ht hDP hInside κ hκ hκ0
    (fun i hi=>hBad i (hSub i hi))
  have hGap' : (((finiteRealRankDot S c j+1:ℕ):ℝ))/36≤
      1+t^2*gapMassDot (pairLongGapDot a b (c j) (c j+t)) κ := by
    simpa only [finiteRealRankDot,P,Nat.cast_add,Nat.cast_one,
      pairLongGapDot,if_pos (hRight j hj),gapMassDot] using hGap
  have hRank : 0<((finiteRealRankDot S c j+1:ℕ):ℝ) := by positivity
  have hDen : 0<1+t^2*gapMassDot (pairLongGapDot a b (c j) (c j+t)) κ :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<((finiteRealRankDot S c j+1:ℕ):ℝ)/36) hGap'
  unfold longGapReciprocalDot
  apply (div_le_div_iff₀ hDen hRank).2
  linarith [hGap']

theorem longGap_left_rank_bound_dot {ι : Type*} (S : Finset ι) (c : ι→ℝ)
    {a b t : ℝ} (hab : a<b) (ht : 0<t)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)))
    (hLeft : ∀ i∈S,c i+t≤a)
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ x,0≤κ x)
    (hBad : ∀ i∈S,1<4*t^2*(∫ q in cellNonupleDot (c i) (c i+t),κ q))
    {j : ι} (hj : j∈S) :
    longGapReciprocalDot a b (c j) (c j+t) t κ≤
      36/((finiteRealRankDot S (fun i=> -c i) j+1:ℕ):ℝ) := by
  let P := S.filter (fun i=> -c i< -c j)
  have hSub : ∀ i∈P,i∈S := fun i hi=>(Finset.mem_filter.mp hi).1
  have hDP : (↑P : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)) :=
    fun i hi k hk hne=>hD (hSub i hi) (hSub k hk) hne
  have hInside : ∀ i∈P,c j+t≤c i ∧ c i+t≤a := by
    intro i hi
    exact ⟨equalCell_before_dot S c ht hD hj (hSub i hi)
      (neg_lt_neg_iff.mp (Finset.mem_filter.mp hi).2),hLeft i (hSub i hi)⟩
  have hGap := finite_equal_cell_gap_mass_dot P c ht hDP hInside κ hκ hκ0
    (fun i hi=>hBad i (hSub i hi))
  have hNotRight : ¬ b≤c j := by linarith [hLeft j hj]
  have hGap' : ((finiteRealRankDot S (fun i=> -c i) j+1:ℕ):ℝ)/36≤
      1+t^2*gapMassDot (pairLongGapDot a b (c j) (c j+t)) κ := by
    simpa only [finiteRealRankDot,P,Nat.cast_add,Nat.cast_one,
      pairLongGapDot,if_neg hNotRight,if_pos (hLeft j hj),gapMassDot] using hGap
  have hRank : 0<((finiteRealRankDot S (fun i=> -c i) j+1:ℕ):ℝ) := by positivity
  have hDen : 0<1+t^2*gapMassDot (pairLongGapDot a b (c j) (c j+t)) κ :=
    lt_of_lt_of_le (by positivity : (0:ℝ)<((finiteRealRankDot S (fun i=> -c i) j+1:ℕ):ℝ)/36) hGap'
  unfold longGapReciprocalDot
  apply (div_le_div_iff₀ hDen hRank).2
  linarith [hGap']

/-- The explicit actual rank bound sums to 144 times the
fourth root, for either ordering. -/
theorem longGap_rank_sum_dot {ι : Type*} (S : Finset ι) (label w : ι→ℝ)
    (hl : Set.InjOn label (↑S : Set ι))
    (hw : ∀ j∈S,w j≤36/((finiteRealRankDot S label j+1:ℕ):ℝ)) :
    (∑ j∈S,w j)≤144*fourthRootDot (S.card:ℝ) := by
  calc
    _ ≤ ∑ j∈S,36/((finiteRealRankDot S label j+1:ℕ):ℝ) := Finset.sum_le_sum hw
    _ = 36*(∑ j∈S,1/((finiteRealRankDot S label j+1:ℕ):ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ 36*(4*fourthRootDot (S.card:ℝ)) :=
      mul_le_mul_of_nonneg_left (finiteRealRank_reciprocal_sum_dot S label hl) (by norm_num)
    _ = _ := by ring

/-- Both orders and the possible one identical cell partition
the literal finite family. -/
theorem longGap_reciprocal_sum_dot {ι : Type*} (S : Finset ι) (c : ι→ℝ)
    {a b t : ℝ} (hab : a<b) (ht : 0<t)
    (hD : (↑S : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)))
    (hOrder : ∀ i∈S,b≤c i ∨ c i+t≤a ∨ (a=c i ∧ b=c i+t))
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ x,0≤κ x)
    (hBad : ∀ i∈S,1<4*t^2*(∫ q in cellNonupleDot (c i) (c i+t),κ q)) :
    (∑ j∈S,longGapReciprocalDot a b (c j) (c j+t) t κ)≤
      1+288*fourthRootDot (S.card:ℝ) := by
  classical
  let R := S.filter (fun j=>b≤c j)
  let L := S.filter (fun j=>c j+t≤a)
  let E := S.filter (fun j=>a=c j ∧ b=c j+t)
  let w : ι→ℝ := fun j=>longGapReciprocalDot a b (c j) (c j+t) t κ
  have hRS : R⊆S := Finset.filter_subset _ _
  have hLS : L⊆S := Finset.filter_subset _ _
  have hES : E⊆S := Finset.filter_subset _ _
  have hSubD (T : Finset ι) (hT : T⊆S) :
      (↑T : Set ι).PairwiseDisjoint (fun i=>Ico (c i) (c i+t)) :=
    fun i hi j hj hne=>hD (hT hi) (hT hj) hne
  have hRSum : (∑ j∈R,w j)≤144*fourthRootDot (R.card:ℝ) :=
    longGap_rank_sum_dot R c w (equalCell_starts_injOn_dot R c ht (hSubD R hRS))
      (fun j hj=>longGap_right_rank_bound_dot R c ht (hSubD R hRS)
        (fun i hi=>(Finset.mem_filter.mp hi).2) κ hκ hκ0 (fun i hi=>hBad i (hRS hi)) hj)
  have hLInj : Set.InjOn (fun j=> -c j) (↑L : Set ι) := by
    intro i hi j hj he
    exact equalCell_starts_injOn_dot L c ht (hSubD L hLS) hi hj (neg_injective he)
  have hLSum : (∑ j∈L,w j)≤144*fourthRootDot (L.card:ℝ) :=
    longGap_rank_sum_dot L (fun i=> -c i) w hLInj
      (fun j hj=>longGap_left_rank_bound_dot L c hab ht (hSubD L hLS)
        (fun i hi=>(Finset.mem_filter.mp hi).2) κ hκ hκ0 (fun i hi=>hBad i (hLS hi)) hj)
  have hEcard : E.card≤1 := by
    by_cases hE : E.Nonempty
    · obtain ⟨j,hj⟩ := hE
      have hEsub : E⊆{j} := by
        intro i hi
        apply Finset.mem_singleton.mpr
        exact equalCell_starts_injOn_dot E c ht (hSubD E hES) hi hj
          ((Finset.mem_filter.mp hi).2.1.symm.trans (Finset.mem_filter.mp hj).2.1)
      simpa using Finset.card_le_card hEsub
    · simp [Finset.not_nonempty_iff_eq_empty.mp hE]
  have hESum : (∑ j∈E,w j)≤1 := by
    calc
      _ ≤ ∑ j∈E,(1:ℝ) :=
        Finset.sum_le_sum fun j _=>(longGapReciprocal_nonneg_le_one_dot a b (c j) (c j+t) t κ hκ0).2
      _ = (E.card:ℝ) := by simp
      _ ≤ 1 := by exact_mod_cast hEcard
  have hRL : Disjoint R L := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have h1 := (Finset.mem_filter.mp hj).2
    have h2 := (Finset.mem_filter.mp hk).2
    linarith
  have hRE : Disjoint (R∪L) E := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    have he := (Finset.mem_filter.mp hk).2
    rcases Finset.mem_union.mp hj with hR|hL
    · have h1 := (Finset.mem_filter.mp hR).2
      linarith [he.1]
    · have h2 := (Finset.mem_filter.mp hL).2
      linarith [he.2]
  have hCover : S=R∪L∪E := by
    ext j
    constructor
    · intro hj
      rcases hOrder j hj with hR|hL|hE
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hj,hR⟩))))
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj,hL⟩))))
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hj,hE⟩))
    · intro hj
      rcases Finset.mem_union.mp hj with hj|hj
      · exact (Finset.mem_union.mp hj).elim (fun h => hRS h) (fun h => hLS h)
      · exact hES hj
  have hCardR : (R.card:ℝ)≤(S.card:ℝ) := by exact_mod_cast Finset.card_le_card hRS
  have hCardL : (L.card:ℝ)≤(S.card:ℝ) := by exact_mod_cast Finset.card_le_card hLS
  change (∑ j∈S,w j)≤_
  calc
    _ = (∑ j∈R,w j)+(∑ j∈L,w j)+(∑ j∈E,w j) := by
      rw [hCover,Finset.sum_union hRE,Finset.sum_union hRL]
    _ ≤ _ := by
      linarith [hRSum,hLSum,hESum,fourthRoot_monotone_dot hCardR,fourthRoot_monotone_dot hCardL]

#print axioms longGapMass_nonneg_dot
#print axioms longGapReciprocal_nonneg_le_one_dot
#print axioms equalCell_starts_injOn_dot
#print axioms equalCell_before_dot
#print axioms longGap_right_rank_bound_dot
#print axioms longGap_left_rank_bound_dot
#print axioms longGap_rank_sum_dot
#print axioms longGap_reciprocal_sum_dot
end Wigner.PaperOneTrapasso
