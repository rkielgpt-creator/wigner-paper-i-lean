module
public import SphereDot
public import ShellKernel
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section
namespace Flandrin
open Finset Complex Real
open scoped ComplexConjugate
noncomputable section
theorem feature_difference {d:ℕ} (k:ℕ) (z w:Fin d→ℂ)
 (hz:∑i,‖z i‖^2=1) (hw:∑i,‖w i‖^2=1) {δ:ℝ} (hδ:0≤δ) (hzw:∀i,‖z i-w i‖≤δ) :
 ∑α∈degreeShell d k,‖shellMon α z-shellMon α w‖^2≤2*(k:ℝ)*d*δ := by
  rw [shell_inner_near k z w hz hw]
  let t:=shellDot z w
  have h1:=unit_prod_power_diff t (dot_unit_bound z w hz hw) k
  have h2:=dot_unit_diff z w hz hδ hzw
  have h3:= Complex.re_le_norm (1-t^k)
  simp only [sub_re,one_re] at h3
  change 2-2*(t^k).re≤_
  nlinarith only [h3,h1,mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) k)]
def signedShell {d:ℕ} (k:ℕ) (ϵ:(Fin d→ℕ)→ℝ) (z:Fin d→ℂ) : ℂ :=
  ∑α∈degreeShell d k,(ϵ α:ℂ)*shellMon α z
theorem signed_near {d:ℕ} (k:ℕ) {ϵ:(Fin d→ℕ)→ℝ} (he:∀i,ϵ i=1 ∨ ϵ i= -1)
 (z w:Fin d→ℂ) (hz:∑i,‖z i‖^2=1) (hw:∑i,‖w i‖^2=1) {δ:ℝ} (hδ:0≤δ)
 (hzw:∀i,‖z i-w i‖≤δ) (hsize:((degreeShell d k).card:ℝ)*(2*(k:ℝ)*d*δ)≤1) :
 ‖signedShell k ϵ z-signedShell k ϵ w‖≤1 := by
  let s:=degreeShell d k
  let v (α:Fin d→ℕ):=‖shellMon α z-shellMon α w‖
  have hv:=feature_difference k z w hz hw hδ hzw
  have hcs:=Finset.sum_mul_sq_le_sq_mul_sq s (fun _=> (1:ℝ)) v
  simp only [one_mul,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one] at hcs
  have ha: (∑α∈s,v α)^2≤1 := hcs.trans ((mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg s.card)).trans hsize)
  have ht: (∑α∈s,v α)≤1 := by nlinarith
  unfold signedShell;rw [←Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans ?_ ht)
  apply Finset.sum_le_sum;intro i _
  rw [←mul_sub,norm_mul]
  rcases he i with h|h <;> simp [h,v]
#print axioms signed_near
end
end Flandrin