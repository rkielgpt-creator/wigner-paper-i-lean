module
public import Std

@[expose] public section

/-!
Algebraic comparison for the two-parameter Mehler estimate in §4.
The intended weight is E(t) = exp(-2t) and the constant c solves 2 E(c) = 1.
All arguments are given in an ordered field. The analytic Mehler identity
and the representation of J by maximizers are separate inputs.
-/
namespace Wigner.Strip

open Lean.Grind Std

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

omit [IsLinearOrder R] [OrderedRing R] in
theorem div_cancel_pos (a : R) {b : R} (hb : 0 < b) : (a / b) * b = a := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel
      (Preorder.ne_of_gt hb), Semiring.mul_one]

theorem fractions_le {a b c d : R} (hb : 0 < b) (hd : 0 < d)
    (h : a * d ≤ c * b) : a / b ≤ c / d := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos hb hd)).mp
  have h1 := div_cancel_pos a hb
  have h2 := div_cancel_pos c hd
  have h3 : (a / b) * (b * d) = a * d := by rw [← Semiring.mul_assoc, h1]
  have h4 : (c / d) * (b * d) = c * b := by
    rw [CommSemiring.mul_comm b d, ← Semiring.mul_assoc, h2]
  rw [h3, h4]
  exact h

/-- The Mehler radial coefficient in weight coordinates. -/
def pair (x y : R) : R := (1-x)*(1-y)/(1-x*y)

/-- The hyperbolic tangent in weight coordinates. -/
def slope (x : R) : R := (1-x)/(1+x)

theorem two_slopes {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (slope x + slope y) * ((1+x)*(1+y)) = 2*(1-x*y) := by
  have h1 : 0 < 1+x := by grind
  have h2 : 0 < 1+y := by grind
  have h3 : slope x * (1+x) = 1-x := div_cancel_pos _ h1
  have h4 : slope y * (1+y) = 1-y := div_cancel_pos _ h2
  calc
    _ = (slope x * (1+x)) * (1+y) + (slope y * (1+y)) * (1+x) := by grind
    _ = _ := by rw [h3, h4]; grind

/-- Reduction to the cleared polynomial with the product of weights unchanged. -/
theorem pair_lower {x y X Y : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : x*y < 1) (he : X*Y = x*y)
    (hc : (1-x*y)^2 ≤ (1-X)*(1-Y)*((1+x)*(1+y))) :
    slope x + slope y ≤ 2 * pair X Y := by
  have h1 : 0 < 1+x := by grind
  have h2 : 0 < 1+y := by grind
  have h3 : 0 < 1-X*Y := by grind
  have h4 := OrderedRing.mul_pos h1 h2
  have h5 := two_slopes hx hy
  have h6 : pair X Y * (1-X*Y) = (1-X)*(1-Y) := div_cancel_pos _ h3
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos h4 h3)).mp
  rw [← Semiring.mul_assoc (slope x + slope y) _ _, h5]
  have h7 : 2 * pair X Y * ((1+x)*(1+y)*(1-X*Y)) =
      2 * (pair X Y * (1-X*Y)) * ((1+x)*(1+y)) := by grind
  rw [h7, h6, he]
  have h8 : 2 * (1-x*y) * (1-x*y) = 2 * (1-x*y)^2 := by grind
  rw [h8, Semiring.mul_assoc 2 ((1-X)*(1-Y)) _]
  exact OrderedRing.mul_le_mul_of_nonneg_left hc (by grind)

/-- First branch, with X = Y = sqrt(xy). -/
theorem balanced {x y z : R} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : x*y < 1) (hz : z*z = x*y) :
    slope x + slope y ≤ 2 * pair z z := by
  have h : 0 ≤ x+y-2*z := by
    by_cases ok : 0 ≤ x+y-2*z
    · exact ok
    have hn : 0 < 2*z-x-y := by grind
    have hp : 0 < 2*z+x+y := by grind
    have h1 := OrderedRing.mul_pos hn hp
    have h2 := OrderedRing.sq_nonneg (a:=x-y)
    have h3 : (2*z-x-y)*(2*z+x+y) = -((x-y)^2) := by grind
    grind
  apply pair_lower hx hy hl hz
  have h1 := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=1-z)) h
  have h2 : (1-z)*(1-z)*((1+x)*(1+y)) - (1-x*y)^2 =
      (1-z)^2*(x+y-2*z) := by grind
  exact OrderedAdd.sub_nonneg_iff.mp (h2.symm ▸ h1)

/-- Second branch. Clearing the denominators gives a two-factor certificate. -/
theorem shifted {x y X Y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (hy1 : y ≤ 1)
    (hl : x*y < 1) (hgap : 4*x ≤ y) (hX : X = 2*x) (hY : 2*Y = y) :
    slope x + slope y ≤ 2 * pair X Y := by
  apply pair_lower hx hy hl (by grind)
  have h0 := OrderedRing.mul_le_mul_of_nonneg_left hy1 hx
  have h1 : 0 ≤ 1+2*x-y := by grind
  have h2 : 0 ≤ y-x*y-2*x := by grind
  have h3 := OrderedRing.mul_nonneg h1 h2
  have h4 : 2*((1-X)*(1-Y)*((1+x)*(1+y)) - (1-x*y)^2) =
      (1+2*x-y)*(y-x*y-2*x) := by grind
  grind

/-- Algebraic laws of the weight needed to make the parameter choices. -/
structure Decay (R : Type u) [Field R] [LE R] [LT R] where
  E : R → R
  at_zero : E 0 = 1
  add : ∀ r s, E (r+s) = E r * E s
  pos : ∀ r, 0 < E r
  decreases : ∀ {r s}, r < s → E s < E r

namespace Decay

variable (D : Decay R)

omit [OrderedRing R] in
theorem anti {r s : R} (h : r ≤ s) : D.E s ≤ D.E r := by
  rcases PartialOrder.le_iff_lt_or_eq.mp h with h | h
  · exact Preorder.le_of_lt (D.decreases h)
  · rw [h]
    exact le_refl _

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem below_one {t : R} (ht : 0 < t) : D.E t < 1 := by
  rw [← D.at_zero]
  exact D.decreases ht

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem product_below_one {t u : R} (hs : 0 < t+u) : D.E t * D.E u < 1 := by
  rw [← D.add]
  exact D.below_one hs

/-- Uniform radial lower bound once t and u are bounded below. -/
theorem pair_uniform {m t u : R} (hm : 0 < m) (ht : m ≤ t) (hu : m ≤ u) :
    0 < (1-D.E m)^2 ∧ (1-D.E m)^2 ≤ pair (D.E t) (D.E u) := by
  have h0 := D.below_one hm
  have h1 : 0 < 1-D.E m := by grind
  have h2 : (1-D.E m)^2 = (1-D.E m)*(1-D.E m) := by grind
  have h3 : 0 < (1-D.E m)^2 := by rw [h2]; exact OrderedRing.mul_pos h1 h1
  have h4 : 1-D.E m ≤ 1-D.E t := by have := D.anti ht; grind
  have h5 : 1-D.E m ≤ 1-D.E u := by have := D.anti hu; grind
  have h6 := OrderedRing.mul_le_mul_of_nonneg_right h4 (Preorder.le_of_lt h1)
  have h7 := OrderedRing.mul_le_mul_of_nonneg_left (c:=1-D.E t) h5 (by grind)
  have h8 := D.product_below_one (t:=t) (u:=u) (by grind)
  have h9 := OrderedRing.mul_pos (D.pos t) (D.pos u)
  have h10 : 0 < 1-D.E t*D.E u := by grind
  have h11 : 1-D.E t*D.E u ≤ 1 := by grind
  have h12 := OrderedRing.mul_le_mul_of_nonneg_left h11 (Preorder.le_of_lt h3)
  refine ⟨h3, ?_⟩
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right h10).mp
  unfold pair
  rw [div_cancel_pos _ h10]
  grind

/-- The scalar action at a test parameter p, with W standing for the squared radius. -/
def action (W a p : R) : R := W * slope (D.E p) - 2*a*p

/-- Comparison at arbitrary finite p,q. The energy terms do not require that
    either parameter be a maximizer. The same t,u achieve both inequalities. -/
theorem comparison {p q a b W m c : R} (hW : 0 ≤ W) (hab : a ≤ b)
    (hq : 0 ≤ q) (hm : 0 < m) (hm2 : 2*m ≤ p)
    (hmc : m ≤ c) (hc : 2*D.E c = 1) :
    ∃ t u : R, m ≤ t ∧ m ≤ u ∧ t+u=p+q ∧
      (0 < (1-D.E m)^2 ∧ (1-D.E m)^2 ≤ pair (D.E t) (D.E u)) ∧
      (D.action W a p + D.action W b q)/2 - c*(b-a) ≤
        W * pair (D.E t) (D.E u) - a*t - b*u := by
  have hx := Preorder.le_of_lt (D.pos p)
  have hy := Preorder.le_of_lt (D.pos q)
  have hy1 : D.E q ≤ 1 := by rw [← D.at_zero]; exact D.anti hq
  have hl := D.product_below_one (t:=p) (u:=q) (by grind)
  have finish : ∀ t u : R, m ≤ t → m ≤ u → t+u=p+q →
      slope (D.E p) + slope (D.E q) ≤ 2*pair (D.E t) (D.E u) →
      a*t+b*u ≤ a*p+b*q+c*(b-a) →
      (D.action W a p + D.action W b q)/2 - c*(b-a) ≤
        W * pair (D.E t) (D.E u) - a*t - b*u := by
    intro t u _ _ _ hpair hcost
    have h1 := OrderedRing.mul_le_mul_of_nonneg_left hpair hW
    have h2 := div_cancel_pos (D.action W a p + D.action W b q) (b:=2) (by grind)
    unfold action at h2 ⊢
    grind
  by_cases hsmall : p-q ≤ 2*c
  · let z := (p+q)/2
    have hz : z*2 = p+q := div_cancel_pos _ (by grind)
    have hmz : m ≤ z := by grind
    have hs : z+z = p+q := by grind
    have he : D.E z * D.E z = D.E p * D.E q := by rw [← D.add, hs, D.add]
    have hpair := balanced hx hy hl he
    have hstep : 0 ≤ b-a := by grind
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left hsmall hstep
    have h4 : 2*(a*z+b*z) = (a+b)*(p+q) := by grind
    have hcost : a*z+b*z ≤ a*p+b*q+c*(b-a) := by grind
    exact ⟨z, z, hmz, hmz, hs, D.pair_uniform hm hmz hmz, finish z z hmz hmz hs hpair hcost⟩
  · let t := p-c
    let u := q+c
    have ht : m ≤ t := by unfold t; grind
    have hu : m ≤ u := by unfold u; grind
    have hs : t+u = p+q := by unfold t u; grind
    have hX : D.E t = 2*D.E p := by
      have h : t+c=p := by unfold t; grind
      have h1 : D.E p = D.E t * D.E c := by rw [← D.add, h]
      grind
    have hY : 2*D.E u = D.E q := by
      unfold u
      rw [D.add]
      grind
    have hgap : 4*D.E p ≤ D.E q := by
      have h : u ≤ t := by unfold t u; grind
      have h1 := D.anti h
      grind
    have hpair := shifted hx hy hy1 hl hgap hX hY
    have hcost : a*t+b*u ≤ a*p+b*q+c*(b-a) := by unfold t u; grind
    exact ⟨t, u, ht, hu, hs, D.pair_uniform hm ht hu, finish t u ht hu hs hpair hcost⟩

end Decay

#print axioms balanced
#print axioms shifted
#print axioms Decay.pair_uniform
#print axioms Decay.comparison

end Wigner.Strip
