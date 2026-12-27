module
public import LaguerreMoments
public import Mathlib.Analysis.Calculus.Deriv.Polynomial

@[expose] public section
namespace Flandrin
open Polynomial Finset Real
noncomputable section
def lagP (n:ℕ):Polynomial ℝ:=∑j∈range (n+1),Polynomial.monomial j (lagCoeff n j)
theorem lagP_coeff (n j:ℕ):(lagP n).coeff j=lagCoeff n j:=by
 classical
 rw [lagP,Polynomial.finsetSum_coeff]; simp only [Polynomial.coeff_monomial]
 by_cases hj:j ∈ range (n+1)
 · rw [sum_eq_single j]
   · simp
   · intro i hi hij
     simp [Finsupp.single_eq_of_ne hij, hij,Ne.symm hij]
   · exact fun hh=>(hh hj).elim
 · have hnj:n<j:=by simpa only [mem_range,not_lt,Nat.succ_le_iff] using hj
   rw [sum_eq_zero fun i hi=>by
    have h:i≠j:=fun h=>hj (h▸hi)
    simp [Finsupp.single_eq_of_ne h,h,Ne.symm h]]
   simp [lagCoeff,Nat.choose_eq_zero_of_lt hnj]
theorem lagP_eval (n:ℕ)(x:ℝ):(lagP n).eval x=laguerre n x:=by
 rw [laguerre_expanded];simp only [lagP,Polynomial.eval_finsetSum,Polynomial.eval_monomial]
theorem lagCoeff_adjacent (n j:ℕ):((j:ℝ)+1)^2*lagCoeff n (j+1)+((n:ℝ)-j)*lagCoeff n j=0:=by
 by_cases h:j≤n
 · have H:=congrArg ((↑):ℕ→ℝ) (Nat.choose_succ_right_eq n j)
   simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub h] at H
   have hf:(j.factorial:ℝ)≠0:=by positivity
   have ha:((j:ℝ)+1)≠0:=by positivity
   unfold lagCoeff;rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
   field_simp
   linear_combination (norm := ring_nf) -((-1:ℝ)^j)*H
 · simp only [lagCoeff,Nat.choose_eq_zero_of_lt (show n<j+1 by omega),Nat.choose_eq_zero_of_lt (not_le.mp h),Nat.cast_zero,mul_zero,zero_div,add_zero]
theorem lagP_ode (n:ℕ):X*(lagP n).derivative.derivative+(lagP n).derivative-X*(lagP n).derivative+C (n:ℝ)*lagP n=0:=by
 ext j
 cases j with
 | zero=>
  simp only [coeff_add,coeff_sub,coeff_X_mul_zero,coeff_C_mul,coeff_zero,coeff_derivative,lagP_coeff,zero_add,sub_zero,Nat.cast_one,mul_one]
  simpa using lagCoeff_adjacent n 0
 | succ j=>
  simp only [coeff_add,coeff_sub,coeff_X_mul,coeff_C_mul,coeff_zero,coeff_derivative,lagP_coeff,Nat.cast_add,Nat.cast_one,Nat.cast_succ]
  have H:=lagCoeff_adjacent n (j+1); push_cast at H; linear_combination (norm := ring_nf) H
theorem lagP_ode_eval (n:ℕ)(x:ℝ):
 x*(lagP n).derivative.derivative.eval x+(1-x)*(lagP n).derivative.eval x+(n:ℝ)*(lagP n).eval x=0:=by
 have H:=congrArg (Polynomial.eval x) (lagP_ode n)
 simp only [eval_add,eval_sub,eval_mul,eval_X,eval_C,eval_zero] at H
 linarith only [H]
#print axioms lagP_ode_eval
end
end Flandrin