module
public import CarrierVerticalMaximum
public import CarrierPolynomialDegree

@[expose] public section

/-! # The polynomial-growth case of Paper I, Theorem 3.2 -/

noncomputable section
namespace Wigner.NegativeCorrection
open Flandrin

/-- In the case of polynomial upper growth, a finite index on the actual
Schwartz form forces the real trace of the entire extension to be a
convex quadratic polynomial. A bound from below is unnecessary. -/
theorem finite_index_quadratic_of_growth {F : ℂ → ℂ} {k : ℕ}
    (hF : Differentiable ℂ F) (hr : ∀ t : ℝ, (F t).im = 0)
    (hk : IndexLE (subgraphForm (fun q : ℝ => (F q).re)) k)
    {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hg : ∀ x : ℝ, (F x).re ≤ C * (1 + |x|) ^ n) :
    ∃ a b c : ℝ, 0 ≤ a ∧ ∀ x : ℝ, (F x).re = a*x^2 + b*x + c :=
  quadratic_of_vertical_growth hF hr (finite_index_vertical hF hr hk) hC hg

#print axioms finite_index_quadratic_of_growth
end Wigner.NegativeCorrection
