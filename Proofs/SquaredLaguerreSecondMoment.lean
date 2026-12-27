module
public import WeightedLaguerre

@[expose] public section
namespace Flandrin
open Set MeasureTheory Finset Real
noncomputable section
theorem upper_choose_two (k:ℕ):((k+2).choose k:ℝ)=((k:ℝ)+1)*(k+2)/2:=by
 have h:=Nat.choose_mul_factorial_mul_factorial (n:=k+2) (k:=k) (by omega)
 rw [show k+2-k=2 by omega] at h
 have H:=congrArg ((↑):ℕ→ℝ) h
 simp only [Nat.cast_mul,Nat.factorial_succ,Nat.cast_succ] at H
 have hn:(k.factorial:ℝ)≠0:=by positivity
 apply (mul_right_cancel₀ hn)
 norm_num at H
 linarith [H]
theorem intLag02 (n:ℕ):
 (∫u:ℝ in Ioi 0,(u^2*Real.exp (-u)*laguerre n u)*laguerre n u)=6*(n:ℝ)^2+6*n+2:=by
 rw [weighted_lag_sum]
 cases n with
 | zero=>norm_num [weightedLagTerm,lagCoeff]
 | succ n=>
  cases n with
  | zero=>norm_num [weightedLagTerm,lagCoeff,Finset.sum_range_succ]
  | succ n=>
   rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_succ,weighted_lag_low 2 (n+2) n (by omega)]
   simp only [weightedLagTerm,lagCoeff,upper_choose_two,Nat.choose_succ_self_right,Nat.choose_self,Nat.cast_one,mul_one,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ,zero_add]
   have hn:(n.factorial:ℝ)≠0:=by positivity
   have hh:((-1:ℝ)^n)^2=1:=by rw [sq,←mul_pow];simp
   field_simp <;> ring_nf <;> simp [hh] <;> ring
#print axioms intLag02
end
end Flandrin