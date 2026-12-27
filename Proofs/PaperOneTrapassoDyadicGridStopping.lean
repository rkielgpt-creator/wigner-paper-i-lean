module
public import PaperOneTrapassoStoppingComparable
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

/-!
# Actual dyadic containing cells and stop-rule uniqueness

Every real point has its true half-open dyadic floor cell at each
integer scale. The true containing parent is index integer/2;
iterating this gives nested endpoints at larger scales. For
nonnegative continuous curvature the original triple-mass stop
test is monotone along that chain. Hence two stopped cells which
contain the same real point are identical. This is the genuine
disjointness/maximality needed for a finite compact stopping
partition. Existence of small-good and large-bad scales follows
in a separate module.
-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set MeasureTheory
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def gridCellLeftDot (k j : ℤ) : ℝ := dyadicLeftAtScaleDot j ((2:ℝ)^k)
def gridCellRightDot (k j : ℤ) : ℝ := dyadicRightAtScaleDot j ((2:ℝ)^k)

def gridCellDot (k j : ℤ) : Set ℝ := Ico (gridCellLeftDot k j) (gridCellRightDot k j)

def gridCellIndexDot (k : ℤ) (x : ℝ) : ℤ := ⌊x/((2:ℝ)^k)⌋

theorem gridCell_length_dot (k j : ℤ) :
    gridCellRightDot k j-gridCellLeftDot k j=(2:ℝ)^k :=
  dyadic_cell_length_dot j _

theorem gridCell_left_lt_right_dot (k j : ℤ) : gridCellLeftDot k j<gridCellRightDot k j := by
  have h := gridCell_length_dot k j
  have hp : 0<(2:ℝ)^k := by positivity
  linarith

theorem gridCell_contains_dot (k : ℤ) (x : ℝ) :
    x∈gridCellDot k (gridCellIndexDot k x) := by
  let s := (2:ℝ)^k
  have hs : 0<s := by dsimp [s]; positivity
  have h := Int.floor_le (x/s)
  have h' := Int.lt_floor_add_one (x/s)
  change (⌊x/s⌋:ℝ)*s≤x ∧ x<((⌊x/s⌋+1:ℤ):ℝ)*s
  refine ⟨(le_div_iff₀ hs).mp h,?_⟩
  apply (div_lt_iff₀ hs).mp
  simpa only [Int.cast_add,Int.cast_one] using h'

theorem gridCell_contains_unique_dot (k j : ℤ) (x : ℝ) (hx : x∈gridCellDot k j) :
    gridCellIndexDot k x=j := by
  let s := (2:ℝ)^k
  have hs : 0<s := by dsimp [s]; positivity
  change (j:ℝ)*s≤x ∧ x<((j+1:ℤ):ℝ)*s at hx
  unfold gridCellIndexDot
  apply Int.floor_eq_iff.mpr
  exact ⟨(le_div_iff₀ hs).mpr hx.1,by
    have h := (div_lt_iff₀ hs).mpr hx.2
    simpa only [Int.cast_add,Int.cast_one] using h⟩

theorem gridScale_parent_dot (k : ℤ) : (2:ℝ)^(k+1)=2*((2:ℝ)^k) := by
  rw [zpow_add₀ (by norm_num : (2:ℝ)≠0),zpow_one,mul_comm]

theorem gridCell_parent_endpoints_dot (k j : ℤ) :
    gridCellLeftDot (k+1) (j/2)≤gridCellLeftDot k j ∧
      gridCellRightDot k j≤gridCellRightDot (k+1) (j/2) := by
  unfold gridCellLeftDot gridCellRightDot
  rw [gridScale_parent_dot]
  exact dyadic_actual_parent_contains_dot j (by positivity)

theorem gridCell_parent_contains_dot (k j : ℤ) :
    gridCellDot k j⊆gridCellDot (k+1) (j/2) := by
  intro x hx
  have h := gridCell_parent_endpoints_dot k j
  exact ⟨h.1.trans hx.1,hx.2.trans_le h.2⟩

theorem gridCellIndex_parent_dot (k : ℤ) (x : ℝ) :
    gridCellIndexDot (k+1) x=gridCellIndexDot k x/2 :=
  gridCell_contains_unique_dot (k+1) (gridCellIndexDot k x/2) x
    (gridCell_parent_contains_dot k (gridCellIndexDot k x) (gridCell_contains_dot k x))

/-- Exact nested containing endpoints for all integer scale pairs. -/
theorem gridCell_nested_endpoints_dot {k l : ℤ} (hkl : k≤l) (x : ℝ) :
    gridCellLeftDot l (gridCellIndexDot l x)≤gridCellLeftDot k (gridCellIndexDot k x) ∧
      gridCellRightDot k (gridCellIndexDot k x)≤gridCellRightDot l (gridCellIndexDot l x) := by
  have hStep (j : ℤ) :
      gridCellLeftDot (j+1) (gridCellIndexDot (j+1) x)≤gridCellLeftDot j (gridCellIndexDot j x) ∧
      gridCellRightDot j (gridCellIndexDot j x)≤
        gridCellRightDot (j+1) (gridCellIndexDot (j+1) x) := by
    rw [gridCellIndex_parent_dot]
    exact gridCell_parent_endpoints_dot j (gridCellIndexDot j x)
  have hNat (n : ℕ) :
      gridCellLeftDot (k+(n:ℤ)) (gridCellIndexDot (k+(n:ℤ)) x)≤
        gridCellLeftDot k (gridCellIndexDot k x) ∧
      gridCellRightDot k (gridCellIndexDot k x)≤
        gridCellRightDot (k+(n:ℤ)) (gridCellIndexDot (k+(n:ℤ)) x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hStep (k+(n:ℤ))
      rw [Nat.cast_succ,← add_assoc]
      exact ⟨h.1.trans ih.1,ih.2.trans h.2⟩
  have he : k+((l-k).toNat:ℤ)=l := by
    rw [Int.toNat_of_nonneg (sub_nonneg.mpr hkl)]
    ring
  simpa only [he] using hNat ((l-k).toNat)

def gridCellGoodDot (κ : ℝ→ℝ) (k j : ℤ) : Prop :=
  (((2:ℝ)^k)^2)*(∫ q in cellTripleDot (gridCellLeftDot k j) (gridCellRightDot k j),κ q)≤1

def gridCellStoppedDot (κ : ℝ→ℝ) (k j : ℤ) : Prop :=
  gridCellGoodDot κ k j ∧ ¬ gridCellGoodDot κ (k+1) (j/2)

/-- The actual stop test is monotone from larger containing cells
to smaller ones. This is derived from actual mass and scale. -/
theorem gridCell_good_of_larger_dot (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    {k l : ℤ} (hkl : k≤l) (x : ℝ)
    (hGood : gridCellGoodDot κ l (gridCellIndexDot l x)) :
    gridCellGoodDot κ k (gridCellIndexDot k x) := by
  have h := gridCell_nested_endpoints_dot hkl x
  let a := gridCellLeftDot k (gridCellIndexDot k x)
  let b := gridCellRightDot k (gridCellIndexDot k x)
  let c := gridCellLeftDot l (gridCellIndexDot l x)
  let d := gridCellRightDot l (gridCellIndexDot l x)
  have hk : b-a=(2:ℝ)^k := gridCell_length_dot _ _
  have hl : d-c=(2:ℝ)^l := gridCell_length_dot _ _
  have hs : (2:ℝ)^k≤(2:ℝ)^l := zpow_le_zpow_right₀ (by norm_num) hkl
  have hSub : cellTripleDot a b⊆cellTripleDot c d := by
    intro q hq
    change a-(b-a)≤q ∧ q≤b+(b-a) at hq
    change c-(d-c)≤q ∧ q≤d+(d-c)
    exact ⟨by linarith [h.1,hq.1,hk,hl,hs],by linarith [h.2,hq.2,hk,hl,hs]⟩
  have hMass : (∫ q in cellTripleDot a b,κ q)≤∫ q in cellTripleDot c d,κ q :=
    setIntegral_mono_set hκ.integrableOn_Icc (Filter.Eventually.of_forall hκ0)
      (Filter.Eventually.of_forall hSub)
  have hMass0 : 0≤∫ q in cellTripleDot a b,κ q := integral_nonneg hκ0
  have hSq := pow_le_pow_left₀ (show 0≤(2:ℝ)^k by positivity) hs 2
  change (((2:ℝ)^l)^2)*(∫ q in cellTripleDot c d,κ q)≤1 at hGood
  change (((2:ℝ)^k)^2)*(∫ q in cellTripleDot a b,κ q)≤1
  exact (mul_le_mul hSq hMass hMass0 (by positivity)).trans hGood

theorem gridCell_stopped_unique_dot (κ : ℝ→ℝ) (hκ : Continuous κ) (hκ0 : ∀ q,0≤κ q)
    {k l j m : ℤ} (x : ℝ)
    (hS : gridCellStoppedDot κ k j) (hT : gridCellStoppedDot κ l m)
    (hx : x∈gridCellDot k j) (hx' : x∈gridCellDot l m) :
    k=l ∧ j=m := by
  have hj := gridCell_contains_unique_dot k j x hx
  have hm := gridCell_contains_unique_dot l m x hx'
  subst j
  subst m
  rcases lt_trichotomy k l with h|h|h
  · have hGood := gridCell_good_of_larger_dot κ hκ hκ0
      (show k+1≤l by omega) x hT.1
    rw [gridCellIndex_parent_dot] at hGood
    exact (hS.2 hGood).elim
  · subst l
    exact ⟨rfl,rfl⟩
  · have hGood := gridCell_good_of_larger_dot κ hκ hκ0
      (show l+1≤k by omega) x hS.1
    rw [gridCellIndex_parent_dot] at hGood
    exact (hT.2 hGood).elim

#print axioms gridCell_length_dot
#print axioms gridCell_left_lt_right_dot
#print axioms gridCell_contains_dot
#print axioms gridCell_contains_unique_dot
#print axioms gridScale_parent_dot
#print axioms gridCell_parent_endpoints_dot
#print axioms gridCell_parent_contains_dot
#print axioms gridCellIndex_parent_dot
#print axioms gridCell_nested_endpoints_dot
#print axioms gridCell_good_of_larger_dot
#print axioms gridCell_stopped_unique_dot
end Wigner.PaperOneTrapasso
