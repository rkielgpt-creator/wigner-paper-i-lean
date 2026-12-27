module
public import StripComparison

@[expose] public section

/-!
Endpoint obstruction in §6. The input about the Poisson sequence consists
of the elementary adjacent-term recurrence, nonnegativity, and one partial
sum of mass at least one half after the mode. The variance calculation
is finite and gives the square-root scale without Stirling's formula.
-/
namespace Wigner.Strip

open Lean.Grind Std
open scoped Classical
attribute [local instance] Semiring.natCast

variable {R : Type u} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

section
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

noncomputable def partialSum (p : Nat → R) : Nat → R :=
  Nat.rec (motive := fun _ => R) 0 (fun n prev => prev + p n)
theorem partialSum_zero (p : Nat → R) : partialSum p 0 = 0 := rfl
theorem partialSum_succ (p : Nat → R) (n : Nat) :
    partialSum p (n+1) = partialSum p n + p n := rfl

end

structure Poisson (R : Type u) [Field R] [LE R] (k : Nat) where
  p : Nat → R
  nonneg : ∀ j, 0 ≤ p j
  step : ∀ j, ((j+1 : Nat) : R) * p (j+1) = (k : R) * p j
  mass : ∃ N : Nat, k ≤ N ∧ 1 ≤ 2 * partialSum p (N+1)

namespace Poisson

variable {k : Nat} (P : Poisson R k)

theorem up {j : Nat} (h : j < k) : P.p j ≤ P.p (j+1) := by
  have h1 := OrderedRing.natCast_le_natCast_of_le (R:=R) (j+1) k h
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (P.nonneg j)
  rw [← P.step j] at h2
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left
    (OrderedRing.pos_natCast_of_pos (j+1) (by omega))).mp h2

theorem down {j : Nat} (h : k ≤ j) : P.p (j+1) ≤ P.p j := by
  have h1 := OrderedRing.natCast_le_natCast_of_le (R:=R) k (j+1) (by omega)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (P.nonneg j)
  rw [← P.step j] at h2
  exact (Field.IsOrdered.mul_le_mul_iff_of_pos_left
    (OrderedRing.pos_natCast_of_pos (j+1) (by omega))).mp h2

theorem mode (j : Nat) : P.p j ≤ P.p k := by
  by_cases h : j ≤ k
  · have left : ∀ n : Nat, j+n ≤ k → P.p j ≤ P.p (j+n) := by
      intro n
      induction n with
      | zero => intro _; exact le_refl _
      | succ n ih =>
        intro hle
        exact le_trans (ih (by omega)) (P.up (j:=j+n) (by omega))
    have h1 := left (k-j) (by omega)
    rw [Nat.add_sub_of_le h] at h1
    exact h1
  · have right : ∀ n : Nat, P.p (k+n) ≤ P.p k := by
      intro n
      induction n with
      | zero => exact le_refl _
      | succ n ih => exact le_trans (P.down (j:=k+n) (by omega)) ih
    have h1 := right (j-k)
    rw [Nat.add_sub_of_le (by omega : k ≤ j)] at h1
    exact h1

/-- Exact boundary term of the centered second moment. -/
theorem second_moment (N : Nat) :
    partialSum (fun j => ((j : R)-(k : R))^2 * P.p j) (N+1) =
      (k : R) * partialSum P.p N +
      (k : R) * ((k : R)-(N : R)) * P.p N := by
  induction N with
  | zero =>
    simp only [partialSum_succ, partialSum_zero, Semiring.natCast_zero]
    grind
  | succ n ih =>
    rw [partialSum_succ, ih, partialSum_succ]
    have hs := P.step n
    rw [Semiring.natCast_succ] at hs ⊢
    grind

theorem second_bound {N : Nat} (hN : k ≤ N) :
    partialSum (fun j => ((j : R)-(k : R))^2 * P.p j) (N+1) ≤
      (k : R)*partialSum P.p (N+1) := by
  rw [P.second_moment, partialSum_succ]
  have h1 := OrderedRing.natCast_le_natCast_of_le (R:=R) k N hN
  have h2 := OrderedRing.natCast_le_natCast_of_le (R:=R) 0 k (by omega)
  rw [Semiring.natCast_zero] at h2
  have h3 := OrderedRing.mul_nonneg h2 (P.nonneg N)
  have h4 := OrderedRing.mul_nonpos_of_nonpos_of_nonneg
      (a:=(k:R)-(N:R)) (by grind) h3
  have h5 : (k:R)*((k:R)-(N:R))*P.p N = ((k:R)-(N:R))*((k:R)*P.p N) := by grind
  rw [h5, Semiring.left_distrib]
  grind

/-- A clipped linear function counts the near-mean indices. -/
noncomputable def ramp (s z : R) : R :=
  if z < -2*s then 0 else if 2*s+1 < z then 4*s+1 else z+2*s

theorem ramp_bounds {s z : R} (hs : 1 ≤ s) :
    0 ≤ ramp s z ∧ ramp s z ≤ 5*s := by
  unfold ramp
  split <;> try split
  all_goals grind

theorem ramp_mono {s z : R} (hs : 1 ≤ s) : ramp s z ≤ ramp s (z+1) := by
  unfold ramp
  split <;> try split
  all_goals (try split)
  all_goals (try split)
  all_goals grind

theorem ramp_inside {s z : R} (hz : -2*s ≤ z ∧ z ≤ 2*s) :
    ramp s (z+1) - ramp s z = 1 := by
  unfold ramp
  split <;> try split
  all_goals (try split)
  all_goals (try split)
  all_goals grind

theorem cover_index {s : R} (hs : 1 ≤ s) (hsq : s*s=(k:R)) (j : Nat) :
    4*(k:R)*P.p j ≤ ((j:R)-(k:R))^2 * P.p j +
      4*(k:R)*P.p k*(ramp s (((j+1:Nat):R)-(k:R)) - ramp s ((j:R)-(k:R))) := by
  let z := (j:R)-(k:R)
  have hz : ((j+1:Nat):R)-(k:R)=z+1 := by
    rw [Semiring.natCast_succ]
    unfold z
    grind
  rw [hz]
  have hK : 0 < (k:R) := by
    have hp : 0 < s := by grind
    rw [← hsq]
    exact OrderedRing.mul_pos hp hp
  have hK4 : 0 ≤ 4*(k:R) := by grind
  by_cases h : -2*s ≤ z ∧ z ≤ 2*s
  · have h1 := ramp_inside h
    have h2 := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=z)) (P.nonneg j)
    have h3 := OrderedRing.mul_le_mul_of_nonneg_left (P.mode j) hK4
    change 4*(k:R)*P.p j ≤ z^2 * P.p j + 4*(k:R)*P.p k*(ramp s (z+1) - ramp s z)
    rw [h1, Semiring.mul_one]
    grind
  · have h1 : 4*(k:R) ≤ z^2 := by
      have he : z^2 - 4*(k:R) = (z-2*s)*(z+2*s) := by grind
      have he' : z^2 - 4*(k:R) = (-2*s-z)*(2*s-z) := by grind
      apply OrderedAdd.sub_nonneg_iff.mp
      by_cases hh : 2*s ≤ z
      · rw [he]; exact OrderedRing.mul_nonneg (by grind) (by grind)
      · rw [he']; exact OrderedRing.mul_nonneg (by grind) (by grind)
    have h2 := OrderedRing.mul_le_mul_of_nonneg_right h1 (P.nonneg j)
    have h3 := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hK4 (P.nonneg k))
      (OrderedAdd.sub_nonneg_iff.mpr (ramp_mono (z:=z) hs))
    change 4*(k:R)*P.p j ≤ z^2 * P.p j + 4*(k:R)*P.p k*(ramp s (z+1) - ramp s z)
    grind

theorem cover_sum {s : R} (hs : 1 ≤ s) (hsq : s*s=(k:R)) (N : Nat) :
    4*(k:R)*partialSum P.p N ≤
      partialSum (fun j => ((j:R)-(k:R))^2 * P.p j) N +
      4*(k:R)*P.p k*ramp s ((N:R)-(k:R)) := by
  induction N with
  | zero =>
    simp only [partialSum_zero, Semiring.mul_zero, AddCommMonoid.zero_add]
    have hp : 0 < s := by grind
    have hK : 0 < (k:R) := by rw [← hsq]; exact OrderedRing.mul_pos hp hp
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (P.nonneg _))
      (ramp_bounds hs).1
  | succ n ih =>
    have h1 := P.cover_index hs hsq n
    simp only [partialSum_succ]
    have h2 := OrderedAdd.add_le_add ih h1
    rw [Semiring.left_distrib (4*(k:R)) _ _]
    have h3 : (partialSum (fun j => ((j:R)-(k:R))^2 * P.p j) n +
        4*(k:R)*P.p k*ramp s ((n:R)-(k:R))) +
        (((n:R)-(k:R))^2 * P.p n + 4*(k:R)*P.p k*
        (ramp s (((n+1:Nat):R)-(k:R)) - ramp s ((n:R)-(k:R)))) =
      partialSum (fun j => ((j:R)-(k:R))^2 * P.p j) n +
        ((n:R)-(k:R))^2 * P.p n + 4*(k:R)*P.p k*ramp s (((n+1:Nat):R)-(k:R)) := by grind
    rw [h3] at h2
    exact h2

/-- Elementary lower estimate at the Poisson mode, with s = sqrt(k). -/
theorem lower_mode {s : R} (hs : 1 ≤ s) (hsq : s*s=(k:R)) :
    3 ≤ 40*s*P.p k := by
  obtain ⟨N,hN,hM⟩ := P.mass
  have hp : 0 < s := by grind
  have hK : 0 < (k:R) := by rw [← hsq]; exact OrderedRing.mul_pos hp hp
  have h1 := P.cover_sum hs hsq (N+1)
  have h2 := P.second_bound hN
  have h3 := OrderedRing.mul_le_mul_of_nonneg_left
    (ramp_bounds (z:=((N+1:Nat):R)-(k:R)) hs).2
    (OrderedRing.mul_nonneg (a:=4*(k:R)) (by grind) (P.nonneg k))
  have h4 := OrderedRing.mul_le_mul_of_nonneg_left hM (Preorder.le_of_lt hK)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hK).mp
  grind

end Poisson

/-- The real quadratic form on coefficients (x,y+iz) for a Hermitian minor
    in the convention with first-row entry u−iv. -/
def hermitianForm (a b u v x y z : R) : R :=
  a*x^2 + 2*x*(u*y+v*z) + b*(y^2+z^2)

/-- A vector with a negative value. Positive norm is proved separately. -/
theorem negative_vector {a b u v : R} (ha : 0 < a) (hnorm : 0 < u^2+v^2)
    (hdet : a*b < u^2+v^2) :
    ∃ x y z : R, 0 < x^2+y^2+z^2 ∧ hermitianForm a b u v x y z < 0 := by
  let r := u^2+v^2
  refine ⟨-r,a*u,a*v,?_,?_⟩
  · have h1 := OrderedRing.mul_pos hnorm hnorm
    have h2 := OrderedRing.sq_nonneg (a:=a*u)
    have h3 := OrderedRing.sq_nonneg (a:=a*v)
    have h4 : (-r)^2 = (u^2+v^2)*(u^2+v^2) := by unfold r; grind
    rw [h4]
    grind
  · have h1 : a*b-r < 0 := by unfold r; grind
    have h2 : hermitianForm a b u v (-r) (a*u) (a*v) = a*r*(a*b-r) := by
      unfold hermitianForm r
      grind
    rw [h2]
    exact OrderedRing.mul_neg_of_pos_of_neg (OrderedRing.mul_pos ha hnorm) h1

/-- Quantitative endpoint test. In the application s = sqrt(k), A = exp(-k),
    D = δ_k², T = 2^k. The inputs are a vacuum upper bound, a high-mode
    diagonal upper bound, and a lower bound on the cross term. -/
theorem endpoint_witness {k : Nat} (P : Poisson R k)
    {s A D T C a b u v : R} (hs : 1 ≤ s) (hsq : s*s=(k:R))
    (hamp : s*(D*T)=1) (hA : 0 < A) (hC : 0 ≤ C) (hlarge : 128*C < s)
    (ha : 0 < a) (h0 : a ≤ 2*A) (hdiag : b ≤ C*s)
    (hcross : (k:R)^2*(D*T)*A*P.p k ≤ 4*(u^2+v^2)) :
    ∃ x y z : R, 0 < x^2+y^2+z^2 ∧ hermitianForm a b u v x y z < 0 := by
  have hp : 0 < s := by grind
  have hK : 0 < (k:R) := by rw [← hsq]; exact OrderedRing.mul_pos hp hp
  have hKA := OrderedRing.mul_pos hK hA
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left
    (P.lower_mode hs hsq) (Preorder.le_of_lt hKA)
  have h2 : (k:R)^2*(D*T)*A*P.p k = (k:R)*A*(s*P.p k) := by
    have hk : (k:R)*(D*T)=s := by
      rw [← hsq, Semiring.mul_assoc, hamp, Semiring.mul_one]
    calc
      _ = (k:R)*A*(((k:R)*(D*T))*P.p k) := by grind
      _ = _ := by rw [hk]
  rw [h2] at hcross
  have h3 : 3*((k:R)*A) ≤ 160*(u^2+v^2) := by grind
  have h4 : 0 < u^2+v^2 := by grind
  have h5 := OrderedRing.mul_le_mul_of_nonneg_left hdiag (Preorder.le_of_lt ha)
  have h6 := OrderedRing.mul_le_mul_of_nonneg_right h0
    (OrderedRing.mul_nonneg hC (Preorder.le_of_lt hp))
  have h7 : 320*C < 3*s := by grind
  have h8 := OrderedRing.mul_lt_mul_of_pos_right h7 (OrderedRing.mul_pos hA hp)
  have h9 : 3*s*(A*s) = 3*((k:R)*A) := by grind
  have h10 : 320*C*(A*s) = 160*(2*A*(C*s)) := by grind
  rw [h9, h10] at h8
  have hdet : a*b < u^2+v^2 := by grind
  exact negative_vector ha h4 hdet

#print axioms Poisson.lower_mode
#print axioms negative_vector
#print axioms endpoint_witness

end Wigner.Strip
