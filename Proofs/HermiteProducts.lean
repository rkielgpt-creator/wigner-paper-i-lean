module
public import StripComparison

@[expose] public section

/-!
Finite Hermite estimate used in §3.  Only the algebraic laws of the
nonnegative square root on nonnegative inputs are required.
-/
namespace Wigner.Strip
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

structure SquareRoot (R : Type u) [Field R] [LE R] where
  root : R → R
  positive : ∀ {x}, 0 ≤ x → 0 ≤ root x
  square : ∀ {x}, 0 ≤ x → root x * root x = x

theorem monotone_square {x y : R} (hy : 0 ≤ y) (h : x*x ≤ y*y) : x ≤ y := by
  by_cases hc : x ≤ y
  · exact hc
  have hn : 0 < x-y := by grind
  have hp : 0 < x+y := by grind
  have h1 := OrderedRing.mul_pos hn hp
  have h2 : (x-y)*(x+y)=x*x-y*y := by grind
  rw [h2] at h1
  grind

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Monic Hermite polynomials, with variance parameter h/2. -/
noncomputable def monic (h x : R) (n : Nat) : R :=
  (Nat.rec (motive := fun _ => R × R) (1, x)
    (fun j v => (v.2, x * v.2 - (((j+1:Nat):R)*h/2) * v.1)) n).1
theorem monic_zero (h x : R) : monic h x 0 = 1 := rfl
theorem monic_one (h x : R) : monic h x 1 = x := rfl
theorem monic_step (h x : R) (j : Nat) : monic h x (j+2) =
    x * monic h x (j+1) - (((j+1:Nat):R)*h/2) * monic h x j := rfl

noncomputable def finiteProduct (f : Nat → R) : Nat → R :=
  Nat.rec (motive := fun _ => R) 1 (fun n prev => f n * prev)
theorem finiteProduct_zero (f : Nat → R) : finiteProduct f 0 = 1 := rfl
theorem finiteProduct_succ (f : Nat → R) (n : Nat) :
    finiteProduct f (n+1) = f n * finiteProduct f n := rfl

end

namespace SquareRoot
variable (S : SquareRoot R) {x h : R}

/-- The larger root at j. -/
def larger (h x : R) (j : Nat) : R :=
  (x+S.root (x*x-2*(j:R)*h))/2

theorem radicand {m n : Nat} (hh : 0 ≤ h) (hcut : 2*(n:R)*h ≤ x*x)
    (hm : m ≤ n) : 0 ≤ x*x-2*(m:R)*h := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le (R:=R) m n hm) hh
  grind

theorem larger_bounds {n : Nat} (hx : 0 < x) (hh : 0 ≤ h)
    (hcut : 2*(n:R)*h ≤ x*x) : 0 < S.larger h x n ∧ S.larger h x n ≤ x := by
  have h1 := radicand hh hcut (Nat.le_refl _)
  have h2 := S.positive h1
  have h3 := S.square h1
  have h4 := OrderedRing.natCast_le_natCast_of_le (R:=R) 0 n (by omega)
  rw [Semiring.natCast_zero] at h4
  have h5 := OrderedRing.mul_nonneg h4 hh
  have h6 := monotone_square (Preorder.le_of_lt hx)
    (x:=S.root (x*x-2*(n:R)*h)) (by grind)
  have h7 : S.larger h x n * 2 = x + S.root (x*x-2*(n:R)*h) :=
    div_cancel_pos _ (by grind)
  grind

theorem larger_eq {n : Nat} (hcut : 2*(n:R)*h ≤ x*x) :
    (x - S.larger h x n) * S.larger h x n = (n:R)*h/2 := by
  have h1 := S.square (OrderedAdd.sub_nonneg_iff.mpr hcut)
  have h2 : S.larger h x n * 2 = x + S.root (x*x-2*(n:R)*h) :=
    div_cancel_pos _ (by grind)
  have h3 := div_cancel_pos ((n:R)*h) (b:=2) (by grind)
  grind

theorem larger_antitone {m n : Nat} (hh : 0 ≤ h)
    (hcut : 2*(n:R)*h ≤ x*x) (hm : m ≤ n) : S.larger h x n ≤ S.larger h x m := by
  have h1 := S.square (radicand hh hcut hm)
  have h2 := S.square (OrderedAdd.sub_nonneg_iff.mpr hcut)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le (R:=R) m n hm) hh
  have h4 := monotone_square (S.positive (radicand hh hcut hm))
    (x:=S.root (x*x-2*(n:R)*h)) (by grind)
  have h5 : S.larger h x n * 2 = x + S.root (x*x-2*(n:R)*h) :=
    div_cancel_pos _ (by grind)
  have h6 : S.larger h x m * 2 = x + S.root (x*x-2*(m:R)*h) :=
    div_cancel_pos _ (by grind)
  grind

/-- Multiplicative ratio inequality and positivity, without division by P_n. -/
theorem ratio {n : Nat} (hx : 0 < x) (hh : 0 ≤ h) (hcut : 2*(n:R)*h ≤ x*x) :
    0 < monic h x n ∧ S.larger h x n * monic h x n ≤ monic h x (n+1) := by
  induction n with
  | zero =>
    have hb := S.larger_bounds hx hh hcut
    simp only [monic_zero, Semiring.mul_one]
    exact ⟨OrderedRing.zero_lt_one, hb.2⟩
  | succ n ih =>
    have h1 := radicand hh hcut (Nat.le_succ n)
    have h2 := OrderedAdd.sub_nonneg_iff.mp h1
    obtain ⟨hP,hprev⟩ := ih h2
    have h3 := S.larger_bounds hx hh h2
    have h4 := Preorder.lt_of_lt_of_le (OrderedRing.mul_pos h3.1 hP) hprev
    have h5 := S.larger_antitone hh hcut (Nat.le_succ n)
    have h6 := OrderedRing.mul_le_mul_of_nonneg_right h5 (Preorder.le_of_lt hP)
    have h7 := OrderedAdd.sub_nonneg_iff.mpr (S.larger_bounds hx hh hcut).2
    have h8 := OrderedRing.mul_le_mul_of_nonneg_left (le_trans h6 hprev) h7
    have h9 := S.larger_eq hcut
    rw [← Semiring.mul_assoc, h9] at h8
    refine ⟨h4, ?_⟩
    rw [monic_step]
    grind

theorem monic_product {n : Nat} (hx : 0 < x) (hh : 0 ≤ h) (hcut : 2*(n:R)*h ≤ x*x) :
    0 < finiteProduct (S.larger h x) n ∧
    finiteProduct (S.larger h x) n ≤ monic h x n := by
  induction n with
  | zero =>
    simp only [finiteProduct_zero, monic_zero]
    exact ⟨OrderedRing.zero_lt_one, le_refl _⟩
  | succ n ih =>
    have h1 := OrderedAdd.sub_nonneg_iff.mp (radicand hh hcut (Nat.le_succ n))
    obtain ⟨hp, hlow⟩ := ih h1
    have h2 := (S.larger_bounds hx hh h1).1
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left hlow (Preorder.le_of_lt h2)
    have h4 := (S.ratio hx hh h1).2
    rw [finiteProduct_succ]
    exact ⟨OrderedRing.mul_pos h2 hp,le_trans h3 h4⟩

end SquareRoot

#print axioms SquareRoot.ratio
#print axioms SquareRoot.monic_product
end Wigner.Strip
