module
public import LaguerreMoments

@[expose] public section
namespace Flandrin
open Set MeasureTheory Finset
noncomputable section
def weightedLagTerm (m n j:ℕ) : ℝ := lagCoeff n j*((j+m).factorial:ℝ)*((-1:ℝ)^n*(j+m).choose n)
theorem weighted_lag_sum (m n:ℕ) :
    (∫u:ℝ in Ioi 0,(u^m*Real.exp (-u)*laguerre n u)*laguerre n u)=∑j∈range (n+1),weightedLagTerm m n j := by
  have he (u:ℝ) : (u^m*Real.exp (-u)*laguerre n u)*laguerre n u =
      ∑j∈range (n+1),lagCoeff n j*((u^(j+m)*Real.exp (-u))*laguerre n u) := by
    conv_lhs => rhs;rw [laguerre_expanded]
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; rw [pow_add]; ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun j _=>(lag_mono_integrable (j+m) n).const_mul _)]
  simp_rw [integral_const_mul,lag_monomial_exact,weightedLagTerm]; apply Finset.sum_congr rfl;intros;ring
theorem weighted_lag_low (m n k:ℕ) (hk:k+m≤n) : ∑j∈range k,weightedLagTerm m n j=0 := by
  apply Finset.sum_eq_zero
  intro i hi
  have hh:=Finset.mem_range.mp hi
  simp [weightedLagTerm,Nat.choose_eq_zero_of_lt (show i+m<n by omega)]
theorem intLag01 (n:ℕ) :
  (∫u:ℝ in Ioi 0,(u^1*Real.exp (-u)*laguerre n u)*laguerre n u)=(2*(n:ℝ)+1) := by
  rw [weighted_lag_sum]
  cases n with
  | zero => norm_num [weightedLagTerm,lagCoeff]
  | succ n =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,weighted_lag_low 1 (n+1) n (by omega)]
    simp only [weightedLagTerm,lagCoeff,Nat.choose_succ_self_right,Nat.choose_self,Nat.cast_one,mul_one,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
    have hn : (n.factorial:ℝ) ≠ 0 := by positivity
    have hh : (-1:ℝ)^n * (-1)^n=1 := by rw [←mul_pow];simp
    field_simp <;> norm_num <;> rw [show ((-1:ℝ)^n)^2=1 from (sq _).trans hh] <;> ring
#print axioms weighted_lag_sum
#print axioms intLag01
end
end Flandrin