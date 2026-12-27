module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Complex Finset Real
open scoped ComplexConjugate
noncomputable section
theorem unit_prod_power_diff (v:ℂ) (hv:‖v‖≤1) (k:ℕ) : ‖1-v^k‖≤(k:ℝ)*‖1-v‖ := by
  induction k with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ,show 1-v^k*v=(1-v^k)*v+(1-v) by ring]
    calc _ ≤ ‖(1-v^k)*v‖+‖1-v‖ := norm_add_le _ _
         _ = ‖1-v^k‖*‖v‖+‖1-v‖ := by rw [norm_mul]
         _ ≤ ‖1-v^k‖*1+‖1-v‖ := by gcongr
         _ ≤ ((k+1:ℕ):ℝ)*‖1-v‖ := by push_cast;linarith
def shellDot {d:ℕ} (z w:Fin d→ℂ):ℂ:=∑i,z i*conj (w i)
theorem dot_unit_bound {d:ℕ} (z w:Fin d→ℂ) (hz:∑i,‖z i‖^2=1) (hw:∑i,‖w i‖^2=1) :
 ‖shellDot z w‖≤1 := by
  apply (norm_sum_le _ _).trans
  simp_rw [norm_mul,norm_conj]
  have h (i:Fin d):‖z i‖*‖w i‖≤(‖z i‖^2+‖w i‖^2)/2:=by nlinarith [sq_nonneg (‖z i‖-‖w i‖)]
  refine (Finset.sum_le_sum (fun i _=>h i)).trans ?_
  rw [←Finset.sum_div,Finset.sum_add_distrib,hz,hw];norm_num
theorem dot_unit_diff {d:ℕ} (z w:Fin d→ℂ) (hz:∑i,‖z i‖^2=1) {δ:ℝ} (hδ:0≤δ)
 (hw:∀i,‖z i-w i‖≤δ) :
 ‖1-shellDot z w‖≤(d:ℝ)*δ := by
  have hh:(∑i,z i*conj (z i))=1 := by
    simp_rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,←Complex.ofReal_sum,hz,Complex.ofReal_one]
  rw [←hh,shellDot,←Finset.sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  calc _ ≤ ∑_i:Fin d,δ := by
             apply Finset.sum_le_sum;intro i _
             rw [←mul_sub,←map_sub,norm_mul,norm_conj]
             have h0:=Finset.single_le_sum (f:=fun j:Fin d=>‖z j‖^2) (fun j _=>sq_nonneg _) (Finset.mem_univ i)
             rw [hz] at h0
             exact (mul_le_mul_of_nonneg_left (hw i) (norm_nonneg _)).trans (by nlinarith only [mul_le_mul_of_nonneg_right (show ‖z i‖≤1 by nlinarith) hδ])
       _ = _ := by simp
#print axioms dot_unit_diff
#print axioms dot_unit_bound
end
end Flandrin