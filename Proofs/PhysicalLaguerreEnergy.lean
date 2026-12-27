module
public import CommutingLaguerreODE
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
namespace Flandrin
open Polynomial Set Real MeasureTheory
noncomputable section
def wLag (n:ℕ)(t:ℝ):ℝ:=(-1:ℝ)^n*Real.exp (-t)*(lagP n).eval (2*t)
def dwLag (n:ℕ)(t:ℝ):ℝ:=(-1:ℝ)^n*Real.exp (-t)*(2*(lagP n).derivative.eval (2*t)-(lagP n).eval (2*t))
def ddwLag (n:ℕ)(t:ℝ):ℝ:=(-1:ℝ)^n*Real.exp (-t)*(4*(lagP n).derivative.derivative.eval (2*t)-4*(lagP n).derivative.eval (2*t)+(lagP n).eval (2*t))
theorem wLag_actual (n:ℕ)(t:ℝ):wLag n t=radial n 1 t:=by simp [wLag,radial,lagP_eval]
theorem lagP_twice_eval_deriv (p:Polynomial ℝ)(t:ℝ):HasDerivAt (fun u=>p.eval (2*u)) (2*p.derivative.eval (2*t)) t:=by
 convert (p.hasDerivAt (2*t)).comp t ((hasDerivAt_id t).const_mul 2) using 1 <;> simp [Function.comp_def] <;> ring
theorem lagAmplitudeDeriv (n:ℕ)(t:ℝ):HasDerivAt (fun u=>(-1:ℝ)^n*Real.exp (-u)) (-((-1:ℝ)^n*Real.exp (-t))) t:=by
 convert ((hasDerivAt_id t).neg.exp.const_mul ((-1:ℝ)^n)) using 1 <;> simp <;> ring
theorem wLag_deriv (n:ℕ)(t:ℝ):HasDerivAt (wLag n) (dwLag n t) t:=by
 convert (lagAmplitudeDeriv n t).mul (lagP_twice_eval_deriv (lagP n) t) using 1
 · rfl
 · unfold dwLag;ring
theorem dwLag_deriv (n:ℕ)(t:ℝ):HasDerivAt (dwLag n) (ddwLag n t) t:=by
 convert (lagAmplitudeDeriv n t).mul (((lagP_twice_eval_deriv (lagP n).derivative t).const_mul 2).sub (lagP_twice_eval_deriv (lagP n) t)) using 1
 · rfl
 · unfold ddwLag;simp only [Pi.sub_apply,Pi.mul_apply];ring
theorem physicalLag_ode (n:ℕ)(t:ℝ):t*ddwLag n t+dwLag n t+(2*(n:ℝ)+1-t)*wLag n t=0:=by
 unfold wLag dwLag ddwLag
 linear_combination 2*((-1:ℝ)^n)*Real.exp (-t)*lagP_ode_eval n (2*t)
def soninLag (n:ℕ)(t:ℝ):ℝ:=t*(dwLag n t)^2+(2*(n:ℝ)+1-t)*(wLag n t)^2
theorem soninLag_deriv (n:ℕ)(t:ℝ):HasDerivAt (soninLag n) (-(dwLag n t)^2-(wLag n t)^2) t:=by
 have A:HasDerivAt (fun u:ℝ=>2*(n:ℝ)+1-u) (-1) t:=by simpa using (hasDerivAt_id t).const_sub (2*(n:ℝ)+1)
 convert ((hasDerivAt_id t).mul ((dwLag_deriv n t).pow 2)).add (A.mul ((wLag_deriv n t).pow 2)) using 1
 · unfold soninLag; rfl
 · simp only [Pi.pow_apply,Pi.mul_apply,id_eq];linear_combination -2*dwLag n t*physicalLag_ode n t
theorem soninLag_antitone (n:ℕ):Antitone (soninLag n):=by
 apply antitone_of_deriv_nonpos (fun t=>(soninLag_deriv n t).differentiableAt)
 intro t;rw [(soninLag_deriv n t).deriv];nlinarith [sq_nonneg (wLag n t),sq_nonneg (dwLag n t)]
theorem lagrangian_boundary (n:ℕ)(t:ℝ):
 HasDerivAt (fun u=>u*wLag n u*dwLag n u) (t*(dwLag n t)^2+(t-(2*(n:ℝ)+1))*(wLag n t)^2) t:=by
 convert ((hasDerivAt_id t).mul (wLag_deriv n t)).mul (dwLag_deriv n t) using 1
 · rfl
 · simp only [Pi.pow_apply,Pi.mul_apply,id_eq];linear_combination -wLag n t*physicalLag_ode n t
#print axioms physicalLag_ode
#print axioms soninLag_antitone
#print axioms lagrangian_boundary
end
end Flandrin