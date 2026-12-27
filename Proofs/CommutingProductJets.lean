module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Finset Real
noncomputable section
/-- Broadened notation only for a 1-variable derivative calculation along a
physical line; the functions and first/second derivatives are actual ones. -/
structure Jet2Bound (f:ℝ→ℝ)(B:ℝ):Prop where
 diff:Differentiable ℝ f
 diff1:Differentiable ℝ (deriv f)
 zer:∀t,|f t|≤B
 one:∀t,|deriv f t|≤B
 two:∀t,|deriv (deriv f) t|≤B

theorem Jet2Bound.mul {f g:ℝ→ℝ}{A B:ℝ}(hf:Jet2Bound f A)(hg:Jet2Bound g B):
 Jet2Bound (fun t=>f t*g t) (4*A*B):=by
 have hA:0≤A:=(abs_nonneg _).trans (hf.zer 0)
 have hB:0≤B:=(abs_nonneg _).trans (hg.zer 0)
 have D:deriv (fun t=>f t*g t)=fun t=>deriv f t*g t+f t*deriv g t:=by
  funext t;exact deriv_mul (hf.diff t) (hg.diff t)
 refine ⟨hf.diff.mul hg.diff,?_,?_,?_,?_⟩
 · rw [D];exact (hf.diff1.mul hg.diff).add (hf.diff.mul hg.diff1)
 · intro t;rw [abs_mul];nlinarith [mul_le_mul (hf.zer t) (hg.zer t) (abs_nonneg _) hA,mul_nonneg hA hB]
 · intro t;rw [D]
   apply (abs_add_le _ _).trans;rw [abs_mul,abs_mul]
   nlinarith [mul_le_mul (hf.one t) (hg.zer t) (abs_nonneg _) hA,mul_le_mul (hf.zer t) (hg.one t) (abs_nonneg _) hA,mul_nonneg hA hB]
 · intro t;rw [D]
   have e:deriv (fun u=>deriv f u*g u+f u*deriv g u) t=
    (deriv (deriv f) t*g t+deriv f t*deriv g t)+(deriv f t*deriv g t+f t*deriv (deriv g) t):=by
    apply HasDerivAt.deriv
    exact (((hf.diff1 t).hasDerivAt.mul (hg.diff t).hasDerivAt).add ((hf.diff t).hasDerivAt.mul (hg.diff1 t).hasDerivAt))
   rw [e];apply (abs_add_le _ _).trans
   apply (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans
   simp only [abs_mul]
   nlinarith [mul_le_mul (hf.two t) (hg.zer t) (abs_nonneg _) hA,mul_le_mul (hf.one t) (hg.one t) (abs_nonneg _) hA,mul_le_mul (hf.zer t) (hg.two t) (abs_nonneg _) hA]
theorem prod_jet2 {ι:Type*}(I:Finset ι)(f:ι→ℝ→ℝ)(K:ℝ)(hf:∀i,Jet2Bound (f i) K):
 Jet2Bound (fun t=>∏i∈I,f i t) ((4*K)^I.card):=by
 classical
 induction I using Finset.induction_on with
 | empty=>simp;constructor<;>simp
 | @insert i I hi IH=>
  have H:=(hf i).mul IH
  simpa [prod_insert hi,card_insert_of_notMem hi,pow_succ,mul_comm,mul_left_comm,mul_assoc] using H
#print axioms prod_jet2
end
end Flandrin