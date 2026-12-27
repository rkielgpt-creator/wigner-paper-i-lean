module
public import ProbeSchwartzDecay
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
namespace Flandrin
open Real Complex Polynomial
open scoped ContDiff
noncomputable section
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
#print axioms packetSchwartz
end
end Flandrin