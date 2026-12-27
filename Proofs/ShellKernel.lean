module
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Finset Complex Real
open scoped ComplexConjugate
noncomputable section
def degreeShell (d k:ℕ) : Finset (Fin d→ℕ):=Finset.piAntidiag univ k
def shellMon {d:ℕ} (α:Fin d→ℕ) (z:Fin d→ℂ) : ℂ :=
 (Real.sqrt (Nat.multinomial univ α):ℂ)*∏i,z i^(α i)
theorem monomial_kernel {d:ℕ} (k:ℕ) (z w:Fin d→ℂ):
 ∑α∈degreeShell d k,shellMon α z*conj (shellMon α w)=(∑i,z i*conj (w i))^k := by
  rw [Finset.sum_pow_eq_sum_piAntidiag univ (fun i=>z i*conj (w i)) k]
  apply Finset.sum_congr rfl;intro α _
  let m:ℝ:=Nat.multinomial univ α
  have hm:0≤m:=by dsimp [m];positivity
  have hs:(Real.sqrt m:ℂ)*(Real.sqrt m:ℂ)=(m:ℂ) := by exact_mod_cast Real.mul_self_sqrt hm
  unfold shellMon
  simp only [map_mul,Complex.conj_ofReal,map_prod,map_pow,mul_pow,Finset.prod_mul_distrib]
  change (Real.sqrt m:ℂ) * _ * ((Real.sqrt m:ℂ) * _) = (m:ℂ) * _
  rw [←hs];ring
theorem monomial_norm_sum {d:ℕ} (k:ℕ) (z:Fin d→ℂ):
 ∑α∈degreeShell d k,‖shellMon α z‖^2=(∑i,‖z i‖^2)^k := by
  have H:=monomial_kernel k z z
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at H
  exact_mod_cast H
theorem shell_inner_near {d:ℕ} (k:ℕ) (z w:Fin d→ℂ)
 (hz:∑i,‖z i‖^2=1) (hw:∑i,‖w i‖^2=1) :
 ∑α∈degreeShell d k,‖shellMon α z-shellMon α w‖^2 =
 2-2*((∑i,z i*conj (w i))^k).re := by
  let I:=degreeShell d k
  have h (a b:ℂ) : ‖a-b‖^2=‖a‖^2+‖b‖^2-2*(a*conj b).re := by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,sub_re,sub_im,Complex.mul_re,conj_re,conj_im];ring
  simp_rw [h,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←Complex.re_sum]
  rw [monomial_norm_sum,monomial_norm_sum,monomial_kernel,hz,hw];norm_num
#print axioms monomial_kernel
#print axioms shell_inner_near
end
end Flandrin