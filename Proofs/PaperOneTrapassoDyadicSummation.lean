module
public import PaperOneTrapassoLongScaleSchur
public import Mathlib.Data.Finset.Lattice.Fold

@[expose] public section

/-!
# Exact finite dyadic geometric summation

Nested square roots implement the exact positive one-sixteenth
power used by Cotlar--Stein. The geometric ratio is explicitly
strictly less than one. For a finite set of integer scales a
fixed scale has at most two occurrences of each distance,
proved by splitting into its two ordered directions and mapping
each direction injectively to natural powers. All bounds are
finite, independent of the length of the scale family.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set
open scoped BigOperators

def sixteenthRootDot (x : ℝ) : ℝ := Real.sqrt (eighthRootDot x)

theorem sixteenthRoot_pos_dot {x : ℝ} (hx : 0<x) : 0<sixteenthRootDot x := by
  unfold sixteenthRootDot eighthRootDot fourthRootDot
  positivity

theorem eighthRoot_mul_dot {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    eighthRootDot (x*y)=eighthRootDot x*eighthRootDot y := by
  unfold eighthRootDot
  rw [fourthRoot_mul_dot hx hy,Real.sqrt_mul (fourthRoot_nonneg_dot _)]

theorem sixteenthRoot_mul_dot {x y : ℝ} (hx : 0≤x) (hy : 0≤y) :
    sixteenthRootDot (x*y)=sixteenthRootDot x*sixteenthRootDot y := by
  unfold sixteenthRootDot
  rw [eighthRoot_mul_dot hx hy,Real.sqrt_mul (eighthRoot_nonneg_dot _)]

theorem sixteenthRoot_one_dot : sixteenthRootDot 1=1 := by
  simp [sixteenthRootDot,eighthRootDot,fourthRootDot]

theorem sixteenthRoot_pow_dot {x : ℝ} (hx : 0≤x) (n : ℕ) :
    sixteenthRootDot (x^n)=(sixteenthRootDot x)^n := by
  induction n with
  | zero => simp [sixteenthRoot_one_dot]
  | succ n ih => rw [pow_succ,pow_succ,sixteenthRoot_mul_dot (pow_nonneg hx _) hx,ih]

theorem sixteenthRoot_two_gt_one_dot : 1<sixteenthRootDot 2 := by
  have hStep {x : ℝ} (h : 1<x) : 1<Real.sqrt x :=
    (Real.lt_sqrt (by norm_num : (0:ℝ)≤1)).2 (by simpa only [one_pow] using h)
  exact hStep (hStep (hStep (hStep (by norm_num : (1:ℝ)<2))))

def longGeometricRatioDot : ℝ := 1/sixteenthRootDot 2

theorem longGeometricRatio_pos_lt_one_dot : 0<longGeometricRatioDot ∧ longGeometricRatioDot<1 := by
  have h := sixteenthRoot_two_gt_one_dot
  have h0 : 0<sixteenthRootDot 2 := by linarith
  unfold longGeometricRatioDot
  exact ⟨one_div_pos.mpr h0,(div_lt_one h0).2 h⟩

/-- Elementary exact finite geometric sum cap. -/
theorem finite_geometric_range_bound_dot {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) (n : ℕ) :
    (∑ j∈Finset.range n,r^j)≤1/(1-r) := by
  have hId : (1-r)*(∑ j∈Finset.range n,r^j)=1-r^n := by
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ,mul_add,ih,pow_succ]; ring
  apply (le_div_iff₀ (sub_pos.mpr hr1)).2
  nlinarith [hId,pow_nonneg hr0 n]

theorem finite_geometric_image_bound_dot {ι : Type*} (S : Finset ι) (f : ι→ℕ)
    (hf : Set.InjOn f (↑S : Set ι)) {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    (∑ j∈S,r^(f j))≤1/(1-r) := by
  classical
  let A := S.image f
  have hsub : A⊆Finset.range (S.sup f+1) := by
    intro n hn
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup hj))
  calc
    _ = ∑ n∈A,r^n := (Finset.sum_image hf).symm
    _ ≤ ∑ n∈Finset.range (S.sup f+1),r^n :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _=>pow_nonneg hr0 n)
    _ ≤ _ := finite_geometric_range_bound_dot hr0 hr1 _

theorem finite_int_distance_geometric_bound_dot (S : Finset ℤ) (k : ℤ)
    {r : ℝ} (hr0 : 0≤r) (hr1 : r<1) :
    (∑ j∈S,r^((j-k).natAbs))≤2/(1-r) := by
  classical
  let A := S.filter (fun j=>k≤j)
  let B := S.filter (fun j=>j<k)
  let f : ℤ→ℕ := fun j=>(j-k).natAbs
  have hA : Set.InjOn f (↑A : Set ℤ) := by
    intro i hi j hj he
    have h1 := Int.natAbs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2)
    have h2 := Int.natAbs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2)
    change (i-k).natAbs=(j-k).natAbs at he
    have hh : ((i-k).natAbs:ℤ)=((j-k).natAbs:ℤ) := by exact_mod_cast he
    linarith
  have hB : Set.InjOn f (↑B : Set ℤ) := by
    intro i hi j hj he
    have h1 := Int.natAbs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hi).2.le)
    have h2 := Int.natAbs_of_nonneg (sub_nonneg.mpr (Finset.mem_filter.mp hj).2.le)
    change (i-k).natAbs=(j-k).natAbs at he
    have he' : (k-i).natAbs=(k-j).natAbs := by
      calc
        _ = (i-k).natAbs := by rw [← neg_sub i k,Int.natAbs_neg]
        _ = (j-k).natAbs := he
        _ = _ := by rw [← neg_sub j k,Int.natAbs_neg]
    have hh : ((k-i).natAbs:ℤ)=((k-j).natAbs:ℤ) := by exact_mod_cast he'
    linarith
  have hD : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro j hja hjb
    exact (not_lt_of_ge (Finset.mem_filter.mp hja).2) (Finset.mem_filter.mp hjb).2
  have hCover : S=A∪B := by
    ext j
    simp only [A,B,Finset.mem_union,Finset.mem_filter]
    constructor
    · intro hj
      exact (le_or_gt k j).elim (fun h=>Or.inl ⟨hj,h⟩) (fun h=>Or.inr ⟨hj,h⟩)
    · exact fun h=>h.elim And.left And.left
  change (∑ j∈S,r^(f j))≤_
  rw [hCover,Finset.sum_union hD]
  have h1 := finite_geometric_image_bound_dot A f hA hr0 hr1
  have h2 := finite_geometric_image_bound_dot B f hB hr0 hr1
  calc
    _ ≤ 1/(1-r)+1/(1-r) := add_le_add h1 h2
    _ = _ := by ring

def dyadicScaleDot (k : ℤ) : ℝ := (2:ℝ)^k

theorem dyadicScale_pos_dot (k : ℤ) : 0<dyadicScaleDot k :=
  zpow_pos (by norm_num) _

theorem dyadicScale_monotone_dot : Monotone dyadicScaleDot :=
  fun _ _ h=>zpow_le_zpow_right₀ (by norm_num) h

theorem dyadicScale_ratio_dot {k l : ℤ} (h : l≤k) :
    dyadicScaleDot k/dyadicScaleDot l=(2:ℝ)^((k-l).natAbs) := by
  unfold dyadicScaleDot
  rw [← zpow_sub₀ (by norm_num : (2:ℝ)≠0),← zpow_natCast,
    Int.natAbs_of_nonneg (sub_nonneg.mpr h)]

theorem sixthScale_sqrt_operator_bound_dot {q v : ℝ} (hq : 0<q) (_hv : 0≤v)
    (h : v≤312/eighthRootDot q) :
    Real.sqrt v≤18/sixteenthRootDot q := by
  have hR := eighthRoot_pos_dot hq
  have hS := sixteenthRoot_pos_dot hq
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,h.trans ?_⟩
  rw [div_pow,show (sixteenthRootDot q)^2=eighthRootDot q from Real.sq_sqrt hR.le]
  exact div_le_div_of_nonneg_right (by norm_num) hR.le

theorem sixthScale_dyadic_weight_dot {N : ℝ} (hN : 0<N) {k l : ℤ} (h : l≤k) :
    18/sixteenthRootDot (N*(dyadicScaleDot k/dyadicScaleDot l))=
      (18/sixteenthRootDot N)*longGeometricRatioDot^((k-l).natAbs) := by
  rw [dyadicScale_ratio_dot h,sixteenthRoot_mul_dot hN.le (by positivity),
    sixteenthRoot_pow_dot (by norm_num),longGeometricRatioDot,div_pow,one_pow]
  field_simp [ne_of_gt (sixteenthRoot_pos_dot hN),ne_of_gt (sixteenthRoot_pos_dot (by norm_num : (0:ℝ)<2))] <;> ring

#print axioms sixteenthRoot_pos_dot
#print axioms eighthRoot_mul_dot
#print axioms sixteenthRoot_mul_dot
#print axioms sixteenthRoot_one_dot
#print axioms sixteenthRoot_pow_dot
#print axioms sixteenthRoot_two_gt_one_dot
#print axioms longGeometricRatio_pos_lt_one_dot
#print axioms finite_geometric_range_bound_dot
#print axioms finite_geometric_image_bound_dot
#print axioms finite_int_distance_geometric_bound_dot
#print axioms dyadicScale_pos_dot
#print axioms dyadicScale_monotone_dot
#print axioms dyadicScale_ratio_dot
#print axioms sixthScale_sqrt_operator_bound_dot
#print axioms sixthScale_dyadic_weight_dot
end Wigner.PaperOneTrapasso
