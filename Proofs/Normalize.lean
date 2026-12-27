module
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section

namespace Flandrin
open Polynomial Finset Lagrange
open scoped Polynomial BigOperators

private theorem coeff_prev_nodal (S : Finset ℝ) (hs : S.Nonempty) (v : ℝ → ℝ) :
    (nodal S v).coeff (S.card - 1) = -(∑ i ∈ S, v i) := by
  have hn : 0 < (nodal S v).natDegree := by simpa using hs.card_pos
  have h := Polynomial.nextCoeff_of_natDegree_pos hn
  rw [Lagrange.natDegree_nodal] at h
  rw [← h, Lagrange.nodal, Polynomial.Monic.nextCoeff_prod S _ (fun i _ => monic_X_sub_C (v i))]
  simp

/-- Rational alternant normalization recurrence, equivalently the residue sum at infinity.
No positivity hypothesis on the distinct real nodes; no analytic residue axiom. -/
theorem rate_residue_sum (S : Finset ℝ) :
    ∑ i ∈ S, i * (∏ j ∈ S.erase i, (i+j)/(i-j)) = ∑ i ∈ S, i := by
  classical
  by_cases hzero : S = ∅
  · simp [hzero]
  have hs := Finset.ne_empty_iff_nonempty.mp hzero
  let P := nodal S (fun x : ℝ => -x)
  let Q := nodal S id
  have hdeg : (P - Q).degree < S.card := by
    have h := Polynomial.degree_sub_lt_left (p := P) (q := Q)
      (by simp [P,Q,Lagrange.degree_nodal]) (by exact Lagrange.nodal_ne_zero)
      (by change (∏ i ∈ S, (X - C (-i))).leadingCoeff = (∏ i ∈ S, (X - C i)).leadingCoeff
          rw [(monic_prod_X_sub_C _ _).leadingCoeff,(monic_prod_X_sub_C _ _).leadingCoeff])
    simpa [P,Lagrange.degree_nodal] using h
  have hinter := Lagrange.eq_interpolate (f := P-Q) (s := S) Function.injective_id.injOn hdeg
  have hcoef := congrArg (fun T : ℝ[X] => T.coeff (S.card-1)) hinter
  simp only [Lagrange.interpolate_apply, Polynomial.finsetSum_coeff,
    Polynomial.coeff_C_mul, Polynomial.coeff_sub] at hcoef
  rw [show P.coeff (S.card-1) = ∑ x ∈ S, x by
    change (nodal S (fun x : ℝ => -x)).coeff _ = _
    rw [coeff_prev_nodal S hs, Finset.sum_neg_distrib (f := fun x : ℝ => x), neg_neg],
    show Q.coeff (S.card-1) = -(∑ x ∈ S, x) by exact coeff_prev_nodal S hs id] at hcoef
  have hterm : ∀ i ∈ S, (P-Q).eval (id i) *
      (Lagrange.basis S id i).coeff (S.card-1) =
      2 * (i * ∏ j ∈ S.erase i, (i+j)/(i-j)) := by
    intro i hi
    have hb := Lagrange.leadingCoeff_basis (v:=id) Function.injective_id.injOn hi
    rw [Polynomial.leadingCoeff, Lagrange.natDegree_basis Function.injective_id.injOn hi] at hb
    rw [hb, Polynomial.eval_sub, show (Q.eval (id i)) = 0 by exact Lagrange.eval_nodal_at_node hi, sub_zero]
    simp only [P, Lagrange.eval_nodal, id_eq, sub_neg_eq_add]
    rw [← Finset.mul_prod_erase S (fun x => i + x) hi]
    rw [Finset.prod_div_distrib (fun j => i+j) (fun j => i-j)]
    simp only [div_eq_mul_inv]
    ring
  have ht := Finset.sum_congr rfl hterm
  rw [ht, ← Finset.mul_sum] at hcoef
  linarith

#print axioms rate_residue_sum
end Flandrin
