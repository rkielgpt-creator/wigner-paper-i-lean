module
public import PaperOneTrapassoDyadicStoppingExistence
public import PaperOneTrapassoOverlap
public import Mathlib.Data.Int.Interval

@[expose] public section

/-!
# Exact finite compact stopping partition and localization counts

Uniform compact small and large scale cutoffs bound the selected
integer scales. Their genuine containing floor indices are
bounded by the compact coordinate range divided by the smallest
selected width. Thus a finite product of integer intervals,
filtered by the literal stop predicate, covers every compact
point. Uniqueness proves actual disjointness. The original
parent-bad nonuple bound, intersecting-double comparability and
48-fold overlap are then consequences, not added assumptions.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
attribute [local instance] Classical.propDecidable

/-- Finite grid-index bound for all compact points on scales
above L. -/
theorem gridCellIndex_compact_bound_dot {A B : ℝ} {L : ℤ} :
    ∃ J : ℤ,∀ k≥L,∀ x∈Icc A B, -J≤gridCellIndexDot k x ∧ gridCellIndexDot k x≤J := by
  let m := |A|+|B|
  let s₀ := (2:ℝ)^L
  have hs₀ : 0<s₀ := by dsimp [s₀]; positivity
  let J : ℤ := ⌈m/s₀+1⌉
  have hJ : m/s₀+1≤(J:ℝ) := Int.le_ceil _
  refine ⟨J,?_⟩
  intro k hk x hx
  let s := (2:ℝ)^k
  have hs : 0<s := by dsimp [s]; positivity
  have hsmall : s₀≤s := zpow_le_zpow_right₀ (by norm_num) hk
  have hxAbs : |x|≤m := by
    apply abs_le.mpr
    exact ⟨by linarith [hx.1,neg_abs_le A,abs_nonneg B],
      by linarith [hx.2,le_abs_self B,abs_nonneg A]⟩
  have hRatio : |x/s|≤m/s₀ := by
    rw [abs_div,abs_of_pos hs]
    exact (div_le_div_of_nonneg_right hxAbs hs.le).trans
      (div_le_div_of_nonneg_left (by dsimp [m]; positivity) hs₀ hsmall)
  have hFloor := Int.floor_le (x/s)
  have hFloor' := Int.lt_floor_add_one (x/s)
  have hLow : -(J:ℝ)≤(⌊x/s⌋:ℝ) := by linarith [(abs_le.mp hRatio).1,hJ,hFloor']
  have hHi : (⌊x/s⌋:ℝ)≤(J:ℝ) := by linarith [(abs_le.mp hRatio).2,hJ]
  change -J≤⌊x/s⌋ ∧ ⌊x/s⌋≤J
  exact ⟨by exact_mod_cast hLow,by exact_mod_cast hHi⟩

/-- Finite set of original stopped cells covering each compact
interval. The cells need not be artificially clipped, so their
actual triple/nonuple and short/long kernels are preserved. -/
theorem finite_compact_stopping_partition_dot (κ : ℝ→ℝ) (hκ : Continuous κ)
    (hκ0 : ∀ q,0≤κ q) (hPos : ∃ q,0<κ q) {A B : ℝ} (hAB : A≤B) :
    ∃ F : Finset (ℤ×ℤ),
      (∀ p∈F,gridCellStoppedDot κ p.1 p.2) ∧
      (↑F : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2) ∧
      Icc A B⊆⋃ p∈F,gridCellDot p.1 p.2 := by
  obtain ⟨L,hSmall⟩ := gridCell_uniform_small_good_dot κ hκ hκ0 hAB
  obtain ⟨U,hLarge⟩ := gridCell_uniform_large_bad_dot κ hκ hκ0 hPos hAB
  obtain ⟨J,hJ⟩ := gridCellIndex_compact_bound_dot (A:=A) (B:=B) (L:=L)
  let F := ((Finset.Icc L U).product (Finset.Icc (-J) J)).filter
    (fun p : ℤ×ℤ=>gridCellStoppedDot κ p.1 p.2)
  have hStop : ∀ p∈F,gridCellStoppedDot κ p.1 p.2 :=
    fun p hp=>(Finset.mem_filter.mp hp).2
  refine ⟨F,hStop,?_,?_⟩
  · intro p hp q hq hpq
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have h := gridCell_stopped_unique_dot κ hκ hκ0 x (hStop p hp) (hStop q hq) hx hx'
    exact hpq (Prod.ext h.1 h.2)
  · intro x hx
    obtain ⟨k,hkL,hkU,hStopK⟩ := gridCell_stopped_exists_between_dot κ hSmall hLarge hx
    have hj := hJ k hkL x hx
    let p := (k,gridCellIndexDot k x)
    have hp : p∈F := by
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨hkL,hkU.le⟩,Finset.mem_Icc.mpr hj⟩,hStopK⟩
    exact Set.mem_iUnion.mpr ⟨p,Set.mem_iUnion.mpr ⟨hp,gridCell_contains_dot k x⟩⟩

/-- Original parent failure implies actual nonuple lower mass
on each selected stopped cell, with literal width. -/
theorem gridCell_stopped_mass_data_dot (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    {k j : ℤ} (h : gridCellStoppedDot κ k j) :
    (gridCellRightDot k j-gridCellLeftDot k j)^2*
      (∫ q in cellTripleDot (gridCellLeftDot k j) (gridCellRightDot k j),κ q)≤1 ∧
    1<4*(gridCellRightDot k j-gridCellLeftDot k j)^2*
      (∫ q in cellNonupleDot (gridCellLeftDot k j) (gridCellRightDot k j),κ q) := by
  have hBad : 1<(((2:ℝ)^(k+1))^2)*(∫ q in cellTripleDot
      (gridCellLeftDot (k+1) (j/2)) (gridCellRightDot (k+1) (j/2)),κ q) :=
    lt_of_not_ge h.2
  rw [gridCell_length_dot]
  refine ⟨h.1,?_⟩
  unfold gridCellLeftDot gridCellRightDot at *
  rw [gridScale_parent_dot] at hBad
  exact dyadic_stop_parent_mass_dot j (by positivity) κ hκ hκ0 hBad

/-- Exact ratio bound for every two intersecting selected doubles. -/
theorem gridStopped_double_ratio_dot (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    {k j l m : ℤ} (hI : gridCellStoppedDot κ k j) (hJ : gridCellStoppedDot κ l m)
    {x : ℝ}
    (hx : x∈cellDoubleDot (gridCellLeftDot k j) (gridCellRightDot k j))
    (hx' : x∈cellDoubleDot (gridCellLeftDot l m) (gridCellRightDot l m)) :
    gridCellRightDot k j-gridCellLeftDot k j≤16*(gridCellRightDot l m-gridCellLeftDot l m) := by
  have h1 := gridCell_stopped_mass_data_dot κ hκ hκ0 hI
  have h2 := gridCell_stopped_mass_data_dot κ hκ hκ0 hJ
  have h := cell_stop_comparable_dot (gridCell_left_lt_right_dot k j)
    (gridCell_left_lt_right_dot l m) hx hx' κ hκ hκ0 h1.1 h2.1 h1.2 h2.2
  linarith [h.1]

/-- The original finite actual stopping family has double
multiplicity at most 48. -/
theorem gridStopped_finite_double_overlap_dot (F : Finset (ℤ×ℤ))
    (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    (hStop : ∀ p∈F,gridCellStoppedDot κ p.1 p.2)
    (hDisj : (↑F : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2)) (x : ℝ) :
    (F.filter (fun p=>x∈cellDoubleDot (gridCellLeftDot p.1 p.2) (gridCellRightDot p.1 p.2))).card≤48 :=
  finite_cell_doubles_overlap_dot F (fun p=>gridCellLeftDot p.1 p.2)
    (fun p=>gridCellRightDot p.1 p.2) (fun p _=>gridCell_left_lt_right_dot p.1 p.2)
    hDisj (fun i hi j hj _x hx hx'=>gridStopped_double_ratio_dot κ hκ hκ0 (hStop i hi) (hStop j hj) hx hx') x

/-- Finite actual scale grouping used in the literal Cotlar sums. -/
def gridFamilyScalesDot (F : Finset (ℤ×ℤ)) : Finset ℤ := F.image Prod.fst
def gridFamilyAtScaleDot (F : Finset (ℤ×ℤ)) (k : ℤ) : Finset ℤ :=
  (F.filter (fun p=>p.1=k)).image Prod.snd
def gridFamilyStartDot (k j : ℤ) : ℝ := gridCellLeftDot k j

theorem gridFamilyAtScale_mem_dot (F : Finset (ℤ×ℤ)) (k j : ℤ) :
    j∈gridFamilyAtScaleDot F k ↔ (k,j)∈F := by
  classical
  unfold gridFamilyAtScaleDot
  simp only [Finset.mem_image,Finset.mem_filter]
  constructor
  · rintro ⟨⟨l,m⟩,⟨hp,hl⟩,hm⟩
    change l=k at hl
    change m=j at hm
    subst l
    subst m
    exact hp
  · intro hp
    exact ⟨(k,j),⟨hp,rfl⟩,rfl⟩

theorem gridFamilyStart_right_dot (k j : ℤ) :
    gridFamilyStartDot k j+(2:ℝ)^k=gridCellRightDot k j := by
  unfold gridFamilyStartDot
  linarith [gridCell_length_dot k j]

theorem gridFamilyScale_disjoint_dot (F : Finset (ℤ×ℤ))
    (hDisj : (↑F : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2)) (k : ℤ) :
    (↑(gridFamilyAtScaleDot F k) : Set ℤ).PairwiseDisjoint
      (fun j=>Ico (gridFamilyStartDot k j) (gridFamilyStartDot k j+(2:ℝ)^k)) := by
  intro i hi j hj hne
  change Disjoint (Ico (gridFamilyStartDot k i) (gridFamilyStartDot k i+(2:ℝ)^k))
    (Ico (gridFamilyStartDot k j) (gridFamilyStartDot k j+(2:ℝ)^k))
  rw [gridFamilyStart_right_dot k i,gridFamilyStart_right_dot k j]
  exact hDisj ((gridFamilyAtScale_mem_dot F k i).mp hi)
    ((gridFamilyAtScale_mem_dot F k j).mp hj) (fun h=>hne (congrArg Prod.snd h))

theorem gridFamily_crossOrder_dot (F : Finset (ℤ×ℤ))
    (hDisj : (↑F : Set (ℤ×ℤ)).PairwiseDisjoint (fun p=>gridCellDot p.1 p.2))
    (k l : ℤ) {i j : ℤ} (hi : i∈gridFamilyAtScaleDot F k) (hj : j∈gridFamilyAtScaleDot F l) :
    gridFamilyStartDot k i+(2:ℝ)^k≤gridFamilyStartDot l j ∨
      gridFamilyStartDot l j+(2:ℝ)^l≤gridFamilyStartDot k i ∨
      (gridFamilyStartDot k i=gridFamilyStartDot l j ∧
        gridFamilyStartDot k i+(2:ℝ)^k=gridFamilyStartDot l j+(2:ℝ)^l) := by
  rw [gridFamilyStart_right_dot k i,gridFamilyStart_right_dot l j]
  change gridCellRightDot k i≤gridCellLeftDot l j ∨
    gridCellRightDot l j≤gridCellLeftDot k i ∨
      (gridCellLeftDot k i=gridCellLeftDot l j ∧ gridCellRightDot k i=gridCellRightDot l j)
  by_cases he : (k,i)=(l,j)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · have h := hDisj ((gridFamilyAtScale_mem_dot F k i).mp hi)
      ((gridFamilyAtScale_mem_dot F l j).mp hj) he
    by_cases hle : gridCellLeftDot k i≤gridCellLeftDot l j
    · left
      by_contra hn
      exact Set.disjoint_left.mp h ⟨hle,lt_of_not_ge hn⟩
        ⟨le_rfl,gridCell_left_lt_right_dot l j⟩
    · right
      left
      by_contra hn
      exact Set.disjoint_left.mp h ⟨le_rfl,gridCell_left_lt_right_dot k i⟩
        ⟨le_of_lt (lt_of_not_ge hle),lt_of_not_ge hn⟩

#print axioms gridCellIndex_compact_bound_dot
#print axioms finite_compact_stopping_partition_dot
#print axioms gridCell_stopped_mass_data_dot
#print axioms gridStopped_double_ratio_dot
#print axioms gridStopped_finite_double_overlap_dot
#print axioms gridFamilyAtScale_mem_dot
#print axioms gridFamilyStart_right_dot
#print axioms gridFamilyScale_disjoint_dot
#print axioms gridFamily_crossOrder_dot
end Wigner.PaperOneTrapasso
