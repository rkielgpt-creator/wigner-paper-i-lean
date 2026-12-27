module
public import VariationalGap

@[expose] public section

/-!
Weighted one-term Mehler estimate. The analytic input is the pointwise
inequality obtained by retaining one nonnegative term of the double sum.
The argument below turns it into an angular and radial bound independently
of the pair of indices, including the vacuum case.
-/
namespace Wigner.Strip.Decay
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]
variable (D : Decay R)

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem weight_power (z : R) (n : Nat) : D.E z ^ n = D.E ((n:R)*z) := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero, Semiring.natCast_zero, Semiring.zero_mul, D.at_zero]
  | succ n ih =>
    rw [Semiring.pow_succ, ih, Semiring.natCast_succ, Semiring.right_distrib,
      Semiring.one_mul, D.add]

theorem shifted_estimate {A B a b s z : R} (hA : 0 ≤ A)
    (h : B * D.E a ≤ A * D.E b) (hpar : z+a ≤ b+s) :
    B * D.E s ≤ A * D.E z := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right h (Preorder.le_of_lt (D.pos s))
  rw [Semiring.mul_assoc, Semiring.mul_assoc, ← D.add, ← D.add] at h1
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (D.anti hpar) hA
  have h3 := le_trans h1 h2
  rw [D.add,D.add,← Semiring.mul_assoc,← Semiring.mul_assoc] at h3
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (D.pos a)).mp
  rw [Semiring.mul_assoc B,CommSemiring.mul_comm (D.E s) (D.E a),← Semiring.mul_assoc]
  exact h3

/-- Moving the linear and radial terms into the single exponential. -/
theorem angular_exponent {n m : Nat} (hn : n ≤ m) {h W S c σ t u F κ δ J J' : R}
    (hh : 0 < h) (hS : W ≤ S) (hκ : κ ≤ F)
    (ha : (J+J')/2 + δ - c*((m:R)*h-(n:R)*h) ≤ W*F - ((n:R)*h)*t - ((m:R)*h)*u) :
    ((J+J')/2 + δ + κ*(S-W))/h + ((m-n:Nat):R)*(σ-c) +
      ((n:R)*t+(m:R)*u) ≤ (S*F)/h + ((m-n:Nat):R)*σ := by
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hκ (OrderedAdd.sub_nonneg_iff.mpr hS)
  have h2 : ((m-n:Nat):R)+(n:R)=(m:R) := by
    rw [← Semiring.natCast_add, Nat.sub_add_cancel hn]
  have h3 := div_cancel_pos ((J+J')/2+δ+κ*(S-W)) hh
  have h4 := div_cancel_pos (S*F) hh
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hh).mp
  rw [Semiring.right_distrib, Semiring.right_distrib, h3, Semiring.right_distrib (S*F/h), h4]
  have h5 : ((m-n:Nat):R)*(σ-c)*h =
      ((m-n:Nat):R)*σ*h-c*((m:R)*h-(n:R)*h) := by grind
  rw [h5]
  grind

/-- B is the squared magnitude of a cross-Wigner coefficient at squared
    radius S, A is the Mehler prefactor and h is the Planck parameter. -/
def MehlerTerm (h S A B : R) (n m : Nat) : Prop :=
  ∀ t u : R, 0 < t → 0 < u →
    ((1-D.E (t+u))*B) * (D.E t ^ n * D.E u ^ m) ≤
      A * D.E (S * pair (D.E t) (D.E u)/h)

/-- Quantitative uniform angular and radial gain after retaining one term.
    For the intended E(t)=exp(-2t), both sides are squared quantities. -/
theorem mehler_gain {V W c σ : R} (hV : 0 ≤ V) (hVW : V < W)
    (hc : 2*D.E c = 1) (hσ : c < σ) (htan : ∀ t : R, 1-2*t ≤ D.E t) :
    ∃ d δ κ : R, 0 < d ∧ 0 < δ ∧ 0 < κ ∧ 0 < D.E (σ-c) ∧ D.E (σ-c) < 1 ∧
      ∀ (n m : Nat) (h S A B J J' : R), n ≤ m → 0 < h → 2*((n:R)*h) ≤ V → W ≤ S →
      0 ≤ A → 0 ≤ B → D.Approachable V ((n:R)*h) J → D.Approachable V ((m:R)*h) J' →
      D.MehlerTerm h S A B n m →
      d*B*(D.E σ ^ (m-n)) ≤
        A * D.E (((J+J')/2 + δ + κ*(S-W))/h) * (D.E (σ-c) ^ (m-n)) := by
  obtain ⟨r,δ,κ,hr,hδ,hκ,hmain⟩ :=
    D.action_gap hV hVW hc (D.local_slope_of_tangent htan)
  have h1 := D.below_one (show 0 < 2*r by grind)
  have h2 := D.below_one (show 0 < σ-c by grind)
  refine ⟨1-D.E (2*r),δ,κ,by grind,hδ,hκ,D.pos _,h2,?_⟩
  intro n m h S A B J J' hn hh hcut hS hA hB hJ hJ' hterm
  have h3 := OrderedRing.natCast_le_natCast_of_le (R:=R) 0 n (by omega)
  rw [Semiring.natCast_zero] at h3
  have ha := OrderedRing.mul_nonneg h3 (Preorder.le_of_lt hh)
  have hab := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le (R:=R) n m hn) (Preorder.le_of_lt hh)
  obtain ⟨t,u,ht,hu,hf,hg⟩ := hmain _ _ _ _ ha hcut hab hJ hJ'
  have h4 := hterm t u (Preorder.lt_of_lt_of_le hr ht) (Preorder.lt_of_lt_of_le hr hu)
  rw [D.weight_power, D.weight_power, ← D.add] at h4
  have h5 := D.anti (show 2*r ≤ t+u by grind)
  have h6 : 1-D.E (2*r) ≤ 1-D.E (t+u) := by grind
  have h7 := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_right h6 hB)
    (Preorder.le_of_lt (D.pos ((n:R)*t+(m:R)*u)))
  have h8 := le_trans h7 h4
  have h9 := angular_exponent (σ:=σ) hn hh hS hf hg
  have h10 := D.shifted_estimate hA h8 h9
  rw [D.add,← Semiring.mul_assoc] at h10
  rw [D.weight_power, D.weight_power]
  exact h10

#print axioms angular_exponent
#print axioms mehler_gain

end Wigner.Strip.Decay
