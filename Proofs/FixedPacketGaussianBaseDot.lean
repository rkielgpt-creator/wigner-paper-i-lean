module
public import FixedPacketFrequencyDot
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section

/-! The elementary one-dimensional Gaussian derivative and decay calculation
is adapted without mathematical change from Ryan Kielhorn's existing
ProbeSchwartzDecay.lean (dfb1c32f...) and ProbeSchwartz.lean (e059197e...)
in the exact private Paper I source mirror. -/
noncomputable section
namespace WignerPaperIFixedPacket
open scoped SchwartzMap ComplexConjugate
open Real Complex Polynomial
open scoped ContDiff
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
    convert h using 1; ring

def gpPoly (a:ℝ)(b c:ℂ):Polynomial ℂ:=C (-(a:ℂ))*X^2+C b*X+C c
theorem gpEval (a:ℝ)(b c:ℂ)(x:ℝ):packetGaussian a b c x=Complex.exp ((gpPoly a b c).eval (x:ℂ)):=by simp [packetGaussian,gpPoly]
theorem deriv_poly_exp (P Q:Polynomial ℂ)(x:ℝ):
 deriv (fun t:ℝ=>P.eval (t:ℂ)*Complex.exp (Q.eval (t:ℂ))) x=
 (P.derivative+P*Q.derivative).eval (x:ℂ)*Complex.exp (Q.eval (x:ℂ)):=by
  have H:=((P.hasDerivAt (x:ℂ)).mul ((Complex.hasDerivAt_exp _).comp _ (Q.hasDerivAt (x:ℂ)))).comp_ofReal
  calc
   _= _ := H.deriv
   _= _ := by simp [Function.comp_apply,Polynomial.eval_add,Polynomial.eval_mul];ring
theorem iterated_packet_polynomial (n:ℕ)(a:ℝ)(b c:ℂ):∃P:Polynomial ℂ,∀x:ℝ,
 iteratedDeriv n (packetGaussian a b c) x=P.eval (x:ℂ)*packetGaussian a b c x:=by
  induction n with
  | zero =>exact ⟨1,fun x=>by simp⟩
  | succ n ih =>
    obtain ⟨P,h⟩:=ih
    refine ⟨P.derivative+P*(gpPoly a b c).derivative,?_⟩;intro x
    rw [iteratedDeriv_succ,funext h]
    simp_rw [gpEval]
    exact deriv_poly_exp P _ x
/-- A full genuine Schwartz map, not a shorthand for one test wave or assumed Schwartz norm. -/
def packetSchwartz (a:ℝ)(ha:0<a)(b c:ℂ):SchwartzMap ℝ ℂ where
 toFun:=packetGaussian a b c
 smooth':=by
  have hx:ContDiff ℝ ∞ (fun x:ℝ=>(x:ℂ)):=Complex.ofRealCLM.contDiff
  unfold packetGaussian
  exact Complex.contDiff_exp.comp (((contDiff_const.mul (hx.pow 2)).add (contDiff_const.mul hx)).add contDiff_const)
 decay' k n:=by
  obtain ⟨P,hP⟩:=iterated_packet_polynomial n a b c
  obtain ⟨C,hC⟩:=gaussian_poly_weight a b c ha P k
  refine ⟨C,?_⟩;intro x
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,hP x,Real.norm_eq_abs]
  exact hC x

end WignerPaperIFixedPacket
end
