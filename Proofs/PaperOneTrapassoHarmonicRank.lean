module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Finite harmonic rank bound with quarter-power loss

Elementary quantitative summation for the actual ordered equal
length cells in Trapasso Lemma 4.8. We avoid an asymptotic logarithm
theorem: the fourth-root increments dominate the reciprocal, so the
finite harmonic sum is at most four times the fourth root. Actual
rank of a cell defined by counting predecessors is injective and
bounded by the family cardinal. No unstated ordering of a finite
set or impure count approximation.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Set
open scoped BigOperators
attribute [local instance] Classical.propDecidable

def fourthRootDot (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

theorem fourthRoot_nonneg_dot (x : ℝ) : 0≤fourthRootDot x := Real.sqrt_nonneg _

theorem fourthRoot_monotone_dot : Monotone fourthRootDot :=
  fun _ _ h => Real.sqrt_le_sqrt (Real.sqrt_le_sqrt h)

theorem fourthRoot_pow_four_dot {x : ℝ} (hx : 0≤x) : (fourthRootDot x)^4=x := by
  unfold fourthRootDot
  calc
    _ = ((Real.sqrt (Real.sqrt x))^2)^2 := by ring
    _ = (Real.sqrt x)^2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
    _ = x := Real.sq_sqrt hx

theorem fourthRoot_mul_dot {x y : ℝ} (hx : 0≤x) (_hy : 0≤y) :
    fourthRootDot (x*y)=fourthRootDot x*fourthRootDot y := by
  unfold fourthRootDot
  rw [Real.sqrt_mul hx,Real.sqrt_mul (Real.sqrt_nonneg _)]

/-- The increment of the actual fourth root controls a reciprocal.
The factor four follows from the exact difference-of-fourth-powers,
not from analytic estimates of a logarithm. -/
theorem harmonic_increment_dot (n : ℕ) :
    1/((n+1:ℕ):ℝ) ≤ 4*(fourthRootDot ((n+1:ℕ):ℝ)-fourthRootDot (n:ℝ)) := by
  let u := fourthRootDot ((n+1:ℕ):ℝ)
  let v := fourthRootDot (n:ℝ)
  have hu0 : 0≤u := fourthRoot_nonneg_dot _
  have hv0 : 0≤v := fourthRoot_nonneg_dot _
  have huv : v≤u := fourthRoot_monotone_dot (by exact_mod_cast Nat.le_succ n)
  have hu1 : 1≤u := by
    have hN : (1:ℝ)≤((n+1:ℕ):ℝ) := by
      exact_mod_cast (Nat.succ_le_succ (Nat.zero_le n))
    have hOne : fourthRootDot (1:ℝ)=1 := by simp [fourthRootDot]
    rw [← hOne]
    exact fourthRoot_monotone_dot hN
  have h4u : u^4=((n+1:ℕ):ℝ) := fourthRoot_pow_four_dot (by positivity)
  have h4v : v^4=(n:ℝ) := fourthRoot_pow_four_dot (by positivity)
  have hProd : (u-v)*(u^3+u^2*v+u*v^2+v^3)=1 := by
    calc
      _ = u^4-v^4 := by ring
      _ = _ := by rw [h4u,h4v]; push_cast; ring
  have hv2 : v^2≤u^2 := pow_le_pow_left₀ hv0 huv 2
  have hv3 : v^3≤u^3 := pow_le_pow_left₀ hv0 huv 3
  have hDen : u^3+u^2*v+u*v^2+v^3≤4*u^3 := by
    have h1 := mul_le_mul_of_nonneg_left huv (sq_nonneg u)
    have h2 := mul_le_mul_of_nonneg_left hv2 hu0
    nlinarith
  have hW : 1≤(u-v)*(4*u^3) := by
    rw [← hProd]
    exact mul_le_mul_of_nonneg_left hDen (sub_nonneg.mpr huv)
  have h34 : u^3≤u^4 := by
    calc
      _ = u^3*1 := (mul_one _).symm
      _ ≤ u^3*u := mul_le_mul_of_nonneg_left hu1 (by positivity)
      _ = _ := by ring
  have hLarge : 1≤4*(u-v)*u^4 := by
    calc
      1 ≤ (u-v)*(4*u^3) := hW
      _ = 4*(u-v)*u^3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h34 (by positivity)
  rw [h4u] at hLarge
  exact (div_le_iff₀ (by positivity : (0:ℝ)<((n+1:ℕ):ℝ))).2 hLarge

/-- Uniform elementary bound for the entire finite harmonic sum. -/
theorem finite_harmonic_fourthRoot_dot (n : ℕ) :
    (∑ i∈Finset.range n,1/((i+1:ℕ):ℝ))≤4*fourthRootDot (n:ℝ) := by
  induction n with
  | zero => simp [fourthRootDot]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h := harmonic_increment_dot n
    linarith

/-- Zero-based rank is the actual number of strictly preceding
real labels in the finite family. -/
def finiteRealRankDot {ι : Type*} (S : Finset ι) (a : ι→ℝ) (i : ι) : ℕ :=
  (S.filter (fun j => a j<a i)).card

theorem finiteRealRank_lt_card_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {i : ι} (hi : i∈S) : finiteRealRankDot S a i<S.card := by
  unfold finiteRealRankDot
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).2 ⟨i,hi,?_⟩
  simp [Finset.mem_filter,hi]

theorem finiteRealRank_strict_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    {i j : ι} (hi : i∈S) (hij : a i<a j) :
    finiteRealRankDot S a i<finiteRealRankDot S a j := by
  unfold finiteRealRankDot
  have hsub : S.filter (fun k => a k<a i)⊆S.filter (fun k => a k<a j) := by
    intro k hk
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1,
      (Finset.mem_filter.mp hk).2.trans hij⟩
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset hsub).2 ⟨i,Finset.mem_filter.mpr ⟨hi,hij⟩,?_⟩
  simp [Finset.mem_filter,hi]

theorem finiteRealRank_injOn_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    (ha : Set.InjOn a (↑S : Set ι)) : Set.InjOn (finiteRealRankDot S a) (↑S : Set ι) := by
  intro i hi j hj he
  apply ha hi hj
  rcases lt_trichotomy (a i) (a j) with h|h|h
  · exact (ne_of_lt (finiteRealRank_strict_dot S a hi h) he).elim
  · exact h
  · exact (ne_of_lt (finiteRealRank_strict_dot S a hj h) he.symm).elim

/-- The exact family of reciprocal ranks admits the same harmonic bound,
without assuming the rank enumeration is surjective. -/
theorem finiteRealRank_reciprocal_sum_dot {ι : Type*} (S : Finset ι) (a : ι→ℝ)
    (ha : Set.InjOn a (↑S : Set ι)) :
    (∑ i∈S,1/((finiteRealRankDot S a i+1:ℕ):ℝ))≤4*fourthRootDot (S.card:ℝ) := by
  classical
  let T := S.image (finiteRealRankDot S a)
  have hsub : T⊆Finset.range S.card := by
    intro r hr
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hr
    exact Finset.mem_range.mpr (finiteRealRank_lt_card_dot S a hi)
  calc
    _ = ∑ r∈T,1/((r+1:ℕ):ℝ) := by
      unfold T
      exact (Finset.sum_image (f := fun r : ℕ => (1:ℝ)/((r+1:ℕ):ℝ))
        (finiteRealRank_injOn_dot S a ha)).symm
    _ ≤ ∑ r∈Finset.range S.card,1/((r+1:ℕ):ℝ) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ _ := finite_harmonic_fourthRoot_dot S.card

#print axioms fourthRoot_nonneg_dot
#print axioms fourthRoot_monotone_dot
#print axioms fourthRoot_pow_four_dot
#print axioms fourthRoot_mul_dot
#print axioms harmonic_increment_dot
#print axioms finite_harmonic_fourthRoot_dot
#print axioms finiteRealRank_lt_card_dot
#print axioms finiteRealRank_strict_dot
#print axioms finiteRealRank_injOn_dot
#print axioms finiteRealRank_reciprocal_sum_dot
end Wigner.PaperOneTrapasso
