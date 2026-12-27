module
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Real Finset
noncomputable section
/-- A simple one-sided Stirling constant, obtained from monotonicity, no
asymptotic oracle. -/
theorem factorial_peak_bound (k:ℕ) (hk:0<k) :
 (k.factorial:ℝ) ≤ Real.exp 1 * Real.sqrt (k:ℝ) * ((k:ℝ)/Real.exp 1)^k := by
  obtain ⟨n,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hk.ne'
  have h:=Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  change Stirling.stirlingSeq (n+1)≤ Stirling.stirlingSeq 1 at h
  rw [Stirling.stirlingSeq_one,Stirling.stirlingSeq] at h
  have hh : (0:ℝ)<(n+1:ℕ):=by positivity
  rw [div_le_iff₀ (by positivity)] at h
  rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)] at h
  have H:0<Real.sqrt 2:=by positivity
  calc (↑(n+1).factorial:ℝ)≤_:=h
       _=Real.exp 1*Real.sqrt (↑(n+1):ℝ)*((↑(n+1):ℝ)/Real.exp 1)^(n+1):=by
           push_cast;field_simp
theorem log_shell_window (u:ℝ) (hu:0≤u) : u-u^2≤Real.log (1+u) := by
  apply le_trans _ (Real.le_log_one_add_of_nonneg hu)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sq_nonneg u) hu]
theorem poisson_peak (k:ℕ) (hk:0<k) :
 Real.exp (-1)/Real.sqrt (k:ℝ) ≤ Real.exp (-(k:ℝ))*(k:ℝ)^k/(k.factorial:ℝ) := by
  have hf:=factorial_peak_bound k hk
  have hE:(Real.exp 1)^k=Real.exp (k:ℝ):=by rw [←Real.exp_natCast_mul];congr 1;ring
  have hID : Real.exp (-1)/Real.sqrt (k:ℝ)*
      (Real.exp 1*Real.sqrt (k:ℝ)*((k:ℝ)/Real.exp 1)^k)=Real.exp (-(k:ℝ))*(k:ℝ)^k := by
    rw [div_pow,hE,Real.exp_neg,Real.exp_neg]
    field_simp
  rw [le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq hID
theorem poisson_ratio_window (k:ℕ) (hk:0<k) (u:ℝ) (hu:0≤u) (hs:(k:ℝ)*u^2≤1) :
 Real.exp (-1)*(Real.exp (-(k:ℝ))*(k:ℝ)^k) ≤
 Real.exp (-((k:ℝ)*(1+u)))*((k:ℝ)*(1+u))^k := by
  have hlog:=log_shell_window u hu
  have HE:-(1:ℝ) - k ≤ -(k:ℝ)*(1+u)+(k:ℝ)*Real.log (1+u) := by
    nlinarith only [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α:=ℝ) k),hs]
  have H:=Real.exp_le_exp.mpr HE
  rw [Real.exp_sub,Real.exp_add,Real.exp_natCast_mul,Real.exp_log (by positivity)] at H
  rw [mul_pow,show -((k:ℝ)*(1+u))= -(k:ℝ)*(1+u) by ring]
  calc Real.exp (-1)*(Real.exp (-(k:ℝ))*(k:ℝ)^k)
       = (Real.exp (-1)/Real.exp k)*(k:ℝ)^k := by rw [Real.exp_neg (k:ℝ)];ring
       _≤_:=by simpa only [mul_assoc,mul_comm,mul_left_comm] using mul_le_mul_of_nonneg_right H (pow_nonneg (Nat.cast_nonneg (α:=ℝ) k) k)
#print axioms factorial_peak_bound
#print axioms poisson_ratio_window
end
end Flandrin