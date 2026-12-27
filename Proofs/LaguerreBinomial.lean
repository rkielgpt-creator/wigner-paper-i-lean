module
public import Lap
public import Mathlib.Algebra.Group.ForwardDiff

@[expose] public section
namespace Flandrin
open Finset Nat Function MeasureTheory Set
open scoped BigOperators fwdDiff
noncomputable section
theorem choose_delta_at (n m:ℕ) : (fwdDiff (1:ℕ))^[n] (fun x:ℕ=>(x.choose m:ℝ)) m = (m.choose n:ℝ) := by
  rcases le_or_gt n m with h|h
  · obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le h
    rw [fwdDiff_iter_choose]
    change ((n+k).choose k:ℝ)=((n+k).choose n:ℝ)
    exact_mod_cast (by simpa using (Nat.choose_symm (show n≤n+k by omega)) : (n+k).choose k=(n+k).choose n)
  · obtain ⟨k,hkn⟩:=Nat.exists_eq_add_of_lt h
    have hm : (fwdDiff (1:ℕ))^[m] (fun x:ℕ=>(x.choose m:ℝ))=fun _=>1 := by
      simpa using (fwdDiff_iter_choose (R:=ℝ) 0 m)
    rw [show n=(k+1)+m by omega,Function.iterate_add_apply,hm]
    rw [show k+1=k+1 by rfl,Function.iterate_succ_apply]
    simp [fwdDiff_const,Nat.choose_eq_zero_of_lt (by omega:m<k+1+m),fwdDiff_iter_eq_sum_shift]
theorem laguerre_binomial_cancel (n m:ℕ) :
    ∑ j∈range (n+1), (-1:ℝ)^j * n.choose j * ((m+j).choose m) =
      (-1:ℝ)^n * m.choose n := by
  have h := choose_delta_at n m
  rw [fwdDiff_iter_eq_sum_shift] at h
  simp only [nsmul_eq_mul,mul_one,zsmul_eq_mul,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast] at h
  rw [←h,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj=>?_
  have hle:j≤n:=by simpa using hj
  have hs : (-1:ℝ)^n * (-1)^(n-j)=(-1)^j := by
    rw [show n=j+(n-j) by omega,pow_add]; rw [show j+(n-j)-j=n-j by omega]
    rw [mul_assoc,←mul_pow]; simp
  linear_combination -(n.choose j:ℝ)*((m+j).choose m:ℝ)*hs
#print axioms laguerre_binomial_cancel
end
end Flandrin