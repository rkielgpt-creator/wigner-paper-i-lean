module
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Real Complex Polynomial
noncomputable section
def packetGaussian (a:ℝ)(b c:ℂ)(x:ℝ):ℂ:=Complex.exp (-(a:ℂ)*(x:ℂ)^2+b*x+c)
theorem packetGaussian_norm (a:ℝ)(b c:ℂ)(x:ℝ):
 ‖packetGaussian a b c x‖=Real.exp (-a*x^2+b.re*x+c.re):=by
  unfold packetGaussian;rw [Complex.norm_exp];congr 1
  rw [←Complex.ofReal_pow]
  simp only [Complex.add_re,Complex.mul_re,Complex.neg_re,Complex.neg_im,Complex.ofReal_re,Complex.ofReal_im];ring
theorem real_gaussian_weight (k:ℕ)(a b c:ℝ)(ha:0<a):∃C:ℝ,∀x:ℝ,
 |x|^k*Real.exp (-a*x^2+b*x+c)≤C :=by
  let L:ℝ:=(k:ℝ)+|b|
  refine ⟨Real.exp (L^2/(4*a)+c),?_⟩;intro x
  have hx:|x|≤Real.exp |x|:=by linarith only [Real.add_one_le_exp |x|]
  have hp:|x|^k≤Real.exp ((k:ℝ)*|x|):=by
    rw [Real.exp_natCast_mul];exact pow_le_pow_left₀ (abs_nonneg x) hx k
  have bx:b*x≤|b| * |x|:=by rw [←abs_mul];exact le_abs_self _
  have hquad: -a*x^2+L*|x|≤L^2/(4*a):=by
    apply (le_div_iff₀ (by positivity:0<4*a)).mpr
    have sq:=sq_nonneg (2*a*|x|-L)
    rw [show (2*a*|x|-L)^2=4*a^2*|x|^2-4*a*|x| * L+L^2 by ring,sq_abs] at sq
    nlinarith only [sq]
  calc |x|^k*Real.exp (-a*x^2+b*x+c)≤Real.exp ((k:ℝ)*|x|)*Real.exp (-a*x^2+b*x+c):=mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le
       _≤_:=by rw [←Real.exp_add];apply Real.exp_le_exp.mpr;dsimp [L] at hquad ⊢;nlinarith only [hquad,bx]
theorem gaussian_poly_weight (a:ℝ)(b c:ℂ)(ha:0<a)(P:Polynomial ℂ):∀k:ℕ,∃C:ℝ,∀x:ℝ,
 |x|^k*‖P.eval (x:ℂ)*packetGaussian a b c x‖≤C:=by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    intro k; obtain ⟨A,hA⟩:=hp k;obtain ⟨B,hB⟩:=hq k
    refine ⟨A+B,?_⟩;intro x
    rw [Polynomial.eval_add,add_mul]
    calc _≤|x|^k*(‖P.eval (x:ℂ)*packetGaussian a b c x‖+‖Q.eval (x:ℂ)*packetGaussian a b c x‖):=
           mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)
         _≤_:=by rw [mul_add];exact add_le_add (hA x) (hB x)
  | monomial n t =>
    intro k; obtain ⟨C,hC⟩:=real_gaussian_weight (k+n) a b.re c.re ha
    refine ⟨‖t‖*C,?_⟩;intro x
    simp only [Polynomial.eval_monomial,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,packetGaussian_norm]
    have h:=mul_le_mul_of_nonneg_left (hC x) (norm_nonneg t)
    rw [pow_add] at h
    convert h using 1 <;> ring
#print axioms gaussian_poly_weight
end
end Flandrin