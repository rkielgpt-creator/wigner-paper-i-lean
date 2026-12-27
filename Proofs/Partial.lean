module
public import Normalize
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Polynomial Finset Lagrange
open scoped Polynomial BigOperators
/-- The complete partial fraction decomposition, not just the leading-coefficient
identity. This is used for the signed one-clock deletion proof. -/
theorem allpass_partial (S : Finset ℝ) (u : ℝ) (hu : u ∉ S) :
    (∏ j ∈ S, (u+j)/(u-j)) =
      1 + 2*∑ i ∈ S, i/(u-i) * ∏ j ∈ S.erase i, (i+j)/(i-j) := by
  classical
  let P := nodal S (fun x : ℝ => -x)
  let Q := nodal S id
  have hdeg : (P-Q).degree < S.card := by
    have h := Polynomial.degree_sub_lt_left (p := P) (q := Q)
      (by simp [P,Q,Lagrange.degree_nodal]) (by exact Lagrange.nodal_ne_zero)
      (by change (∏ i ∈ S, (X - C (-i))).leadingCoeff = (∏ i ∈ S, (X - C i)).leadingCoeff
          rw [(monic_prod_X_sub_C _ _).leadingCoeff,(monic_prod_X_sub_C _ _).leadingCoeff])
    simpa [P,Lagrange.degree_nodal] using h
  have h := congrArg (fun p : ℝ[X] => p.eval u) (Lagrange.eq_interpolate (f:=P-Q) (s:=S) Function.injective_id.injOn hdeg)
  have H (i : ℝ) (hi : i ∈ S) : u ≠ id i := by intro e; exact hu (e ▸ hi)
  rw [Lagrange.eval_interpolate_not_at_node _ H,Polynomial.eval_sub] at h
  have he (i : ℝ) (hi : i ∈ S) :
      nodalWeight S id i * (u-id i)⁻¹ * (P-Q).eval (id i) =
        2 * (i/(u-i) * ∏ j ∈ S.erase i, (i+j)/(i-j)) := by
    rw [Polynomial.eval_sub, show Q.eval (id i) = 0 by exact Lagrange.eval_nodal_at_node hi,sub_zero]
    simp only [P,Lagrange.eval_nodal,id_eq,sub_neg_eq_add,nodalWeight]
    rw [← Finset.mul_prod_erase S (fun x => i+x) hi,
        Finset.prod_div_distrib (fun j => i+j) (fun j => i-j),Finset.prod_inv_distrib]
    simp only [div_eq_mul_inv]
    ring
  rw [Finset.sum_congr rfl he,← Finset.mul_sum] at h
  have hn : Q.eval u ≠ 0 := by
    simp only [Q,Lagrange.eval_nodal,id_eq]
    exact Finset.prod_ne_zero_iff.mpr fun x hx => sub_ne_zero.mpr (H _ hx)
  have hq : ((∏ j ∈ S, (u+j)/(u-j))) = P.eval u / Q.eval u := by
    simp [P,Q,Lagrange.eval_nodal,Finset.prod_div_distrib]
  rw [hq,div_eq_iff hn]
  change P.eval u-Q.eval u = Q.eval u * _ at h
  linarith only [h]
#print axioms allpass_partial
end Flandrin
