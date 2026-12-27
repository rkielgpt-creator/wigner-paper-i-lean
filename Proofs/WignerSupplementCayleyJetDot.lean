module
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! Exact noncommutative bidegree≤2 Cayley jets in Supplement Lemma 5.2.
The symmetric comparison has the same full 2-jet; no assumption that
P,Q commute.  The six coefficients are ordered 1,x,y,x²,xy,y².
This finite algebra is not itself a proof of an analytic Cayley lift. -/

namespace Wigner.SupplementPV

@[ext] structure TwoJetDot (R : Type*) where
  c00 : R
  c10 : R
  c01 : R
  c20 : R
  c11 : R
  c02 : R

variable {R : Type*} [Ring R]

def TwoJetDot.mul (A B : TwoJetDot R) : TwoJetDot R where
  c00 := A.c00 * B.c00
  c10 := A.c10 * B.c00 + A.c00 * B.c10
  c01 := A.c01 * B.c00 + A.c00 * B.c01
  c20 := A.c20 * B.c00 + A.c10 * B.c10 + A.c00 * B.c20
  c11 := A.c11 * B.c00 + A.c10 * B.c01 + A.c01 * B.c10 + A.c00 * B.c11
  c02 := A.c02 * B.c00 + A.c01 * B.c01 + A.c00 * B.c02

def cayleyNumeratorJetDot (P Q : R) : TwoJetDot R := ⟨1,P,Q,0,0,0⟩

def cayleyDenominatorJetDot (P Q : R) : TwoJetDot R := ⟨1,-P,-Q,0,0,0⟩

def cayleyJetDot (P Q : R) : TwoJetDot R :=
  ⟨1,P+P,Q+Q,P*P+P*P,P*Q+Q*P+(P*Q+Q*P),Q*Q+Q*Q⟩

def halfCayleyYJetDot (Q H : R) : TwoJetDot R := ⟨1,0,Q,0,0,H⟩

/-- Actual denominator-times-Cayley jet identity for C(A)=(1-A)⁻¹(1+A). -/
theorem cayleyJet_mul_denominator_dot (P Q : R) :
    (cayleyDenominatorJetDot P Q).mul (cayleyJetDot P Q) = cayleyNumeratorJetDot P Q := by
  ext <;> simp [TwoJetDot.mul,cayleyDenominatorJetDot,cayleyJetDot,cayleyNumeratorJetDot] <;> noncomm_ring

/-- This fixes the jet of any actual analytic Cayley map from the exact
denominator-times-Cayley identity, without choosing an inverse series. -/
theorem cayleyJet_unique_dot (P Q : R) (J : TwoJetDot R)
    (h : (cayleyDenominatorJetDot P Q).mul J = cayleyNumeratorJetDot P Q) :
    J = cayleyJetDot P Q := by
  have h00 := congrArg TwoJetDot.c00 h
  have h10 := congrArg TwoJetDot.c10 h
  have h01 := congrArg TwoJetDot.c01 h
  have h20 := congrArg TwoJetDot.c20 h
  have h11 := congrArg TwoJetDot.c11 h
  have h02 := congrArg TwoJetDot.c02 h
  simp [TwoJetDot.mul,cayleyDenominatorJetDot,cayleyNumeratorJetDot] at h00 h10 h01 h20 h11 h02
  have hc10 : J.c10 = P+P := by
    rw [h00] at h10
    exact add_left_cancel (by
      calc -P+J.c10 = P := by simpa using h10
           _ = -P+(P+P) := by abel)
  have hc01 : J.c01 = Q+Q := by
    rw [h00] at h01
    exact add_left_cancel (by
      calc -Q+J.c01 = Q := by simpa using h01
           _ = -Q+(Q+Q) := by abel)
  ext
  · exact h00
  · exact hc10
  · exact hc01
  · dsimp [cayleyJetDot]
    rw [hc10] at h20
    exact add_left_cancel (by
      calc -P*(P+P)+J.c20 = 0 := by simpa using h20
           _ = -P*(P+P)+(P*P+P*P) := by noncomm_ring)
  · dsimp [cayleyJetDot]
    rw [hc10,hc01] at h11
    exact add_left_cancel (by
      calc -P*(Q+Q)+(-Q)*(P+P)+J.c11 = 0 := by simpa using h11
           _ = -P*(Q+Q)+(-Q)*(P+P)+(P*Q+Q*P+(P*Q+Q*P)) := by noncomm_ring)
  · dsimp [cayleyJetDot]
    rw [hc01] at h02
    exact add_left_cancel (by
      calc -Q*(Q+Q)+J.c02 = 0 := by simpa using h02
           _ = -Q*(Q+Q)+(Q*Q+Q*Q) := by noncomm_ring)

/-- The analytic square root of C(yQ) has first coefficient Q and its
second coefficient H solves H+H=Q².  This lemma verifies that jet. -/
theorem halfCayleyYJet_square_dot (Q H : R) (hH : H+H=Q*Q) :
    (halfCayleyYJetDot Q H).mul (halfCayleyYJetDot Q H) = cayleyJetDot 0 Q := by
  ext <;> simp [TwoJetDot.mul,halfCayleyYJetDot,cayleyJetDot]
  calc
    H+Q*Q+H = (H+H)+Q*Q := by abel
    _ = Q*Q+Q*Q := by rw [hH]

/-- The three factors match every coefficient through total degree two,
including xy with both noncommuting words PQ and QP and their exact
coefficients. -/
theorem symmetric_Cayley_two_jet_dot (P Q H : R) (hH : H+H=Q*Q) :
    ((halfCayleyYJetDot Q H).mul (cayleyJetDot P 0)).mul
      (halfCayleyYJetDot Q H) = cayleyJetDot P Q := by
  ext <;> simp [TwoJetDot.mul,halfCayleyYJetDot,cayleyJetDot] <;>
    try noncomm_ring
  calc
    H+Q*Q+H = (H+H)+Q*Q := by abel
    _ = Q*Q+Q*Q := by rw [hH]

/-- A genuine algebraic exact cubic remainder for the Cayley inverse.
A may be any noncommutative ring element, S is its actual left
resolvent. This follows by multiplying the polynomial jet identity,
not by assuming the desired error norm. -/
theorem cayley_resolvent_exact_remainder_dot (A S : R) (hS : S*(1-A)=1) :
    S*(1+A) - (1+A+A+A*A+A*A) = S*(A*A*A+A*A*A) := by
  have hpoly : (1-A)*(1+A+A+A*A+A*A) + (A*A*A+A*A*A) = 1+A := by
    noncomm_ring
  have hpoly' := congrArg (fun X => S*X) hpoly
  rw [mul_add, ← mul_assoc, hS, one_mul] at hpoly'
  exact sub_eq_iff_eq_add.mpr (by simpa [add_comm] using hpoly'.symm)

#print axioms cayleyJet_mul_denominator_dot
#print axioms cayleyJet_unique_dot
#print axioms halfCayleyYJet_square_dot
#print axioms symmetric_Cayley_two_jet_dot
#print axioms cayley_resolvent_exact_remainder_dot

end Wigner.SupplementPV

