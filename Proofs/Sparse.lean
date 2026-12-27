module
public import Mathlib.Algebra.Polynomial.RuleOfSigns
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace Flandrin
open Polynomial Finset
open scoped Polynomial

/-- Descartes' bound is strict in the number of occupied monomials, independently of degree. -/
theorem sparse_variations (P : ℝ[X]) (hP : P ≠ 0) : P.signVariations < P.support.card := by
  by_cases hz : P.eraseLead = 0
  · have he := P.eraseLead_add_monomial_natDegree_leadingCoeff
    rw [hz, zero_add] at he
    rw [← he, Polynomial.signVariations_monomial]
    rw [he, P.card_support_eq_one_of_eraseLead_eq_zero hP hz]
    decide
  · have ih := sparse_variations P.eraseLead hz
    have hstep := P.signVariations_le_eraseLead_succ
    have hc := P.card_support_eraseLead_add_one hP
    omega
termination_by P.support.card
decreasing_by exact P.eraseLead_support_card_lt hP

/-- Positive zeros (with multiplicity) of a nonzero real sparse polynomial. -/
theorem sparse_positive_roots (P : ℝ[X]) (hP : P ≠ 0) :
    P.roots.countP (0 < ·) < P.support.card :=
  lt_of_le_of_lt P.roots_countP_pos_le_signVariations (sparse_variations P hP)

/-- Positive interpolation nodes with any derivative multiplicities may not collectively
annihilate a nonzero polynomial supported on no more monomials than jet conditions. -/
theorem sparse_jet_obstruction (P : ℝ[X]) (hP : P ≠ 0)
    (D : Multiset ℝ) (hpos : ∀ x ∈ D, 0 < x)
    (hjet : ∀ x ∈ D, ∀ j < D.count x, (Polynomial.derivative^[j] P).IsRoot x) :
    D.card < P.support.card := by
  classical
  have hle : D ≤ P.roots := by
    refine Multiset.le_iff_count.mpr fun x => ?_
    rw [Polynomial.count_roots]
    by_cases hx : x ∈ D
    · have hct : 0 < D.count x := (Multiset.count_pos).mpr hx
      have hh : D.count x - 1 < P.rootMultiplicity x := by
        apply (Polynomial.lt_rootMultiplicity_iff_isRoot_iterate_derivative hP).mpr
        intro m hm
        exact hjet x hx m (by omega)
      omega
    · simp [Multiset.count_eq_zero_of_notMem hx]
  have hc := Multiset.countP_le_of_le (0 < ·) hle
  have heq := (Multiset.countP_eq_card (p := (0 < ·))).mpr hpos
  rw [heq] at hc
  exact lt_of_le_of_lt hc (sparse_positive_roots P hP)

#print axioms sparse_variations
#print axioms sparse_positive_roots
#print axioms sparse_jet_obstruction
end Flandrin
