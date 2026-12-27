module
public import FlatShell
public import Mathlib.Analysis.Complex.Liouville

@[expose] public section
namespace Flandrin
open Complex Finset Real Metric
noncomputable section
def shellRad {d:ℕ} (z:Fin d→ℂ):ℝ:=Real.sqrt (∑i,‖z i‖^2)
theorem shellRad_nonneg {d:ℕ} (z:Fin d→ℂ):0≤shellRad z:=Real.sqrt_nonneg _
theorem shellRad_sq {d:ℕ} (z:Fin d→ℂ):(shellRad z)^2=∑i,‖z i‖^2 :=
 Real.sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))
theorem signed_homogeneous {d k:ℕ} (ϵ:(Fin d→ℕ)→ℝ) (u:ℂ) (z:Fin d→ℂ):
 signedShell k ϵ (fun i=>u*z i)=u^k*signedShell k ϵ z := by
  unfold signedShell;rw [Finset.mul_sum];apply Finset.sum_congr rfl;intro α hα
  have hs:∑i,α i=k := (mem_piAntidiag.mp hα).1
  unfold shellMon;simp only [mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,hs];ring
theorem signed_global_bound {d k:ℕ} {ϵ:(Fin d→ℕ)→ℝ} {B:ℝ} (hB:0≤B)
 (H:∀w:Fin d→ℂ,(∑i,‖w i‖^2)=1 → ‖signedShell k ϵ w‖≤B) (z:Fin d→ℂ) (hr:0<shellRad z):
 ‖signedShell k ϵ z‖≤(shellRad z)^k*B := by
  let r:=shellRad z
  let w:Fin d→ℂ:=fun i=>(r:ℂ)⁻¹*z i
  have hn:(∑i,‖w i‖^2)=1 := by
    simp only [w,norm_mul,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,mul_pow,←Finset.mul_sum,←shellRad_sq,inv_pow]
    rw [abs_of_pos (show 0<r from hr)];exact inv_mul_cancel₀ (pow_ne_zero 2 hr.ne')
  have he:(fun i=>(r:ℂ)*w i)=z:=by
    funext i;dsimp [w];rw [←mul_assoc,mul_inv_cancel₀ (by exact_mod_cast hr.ne'),one_mul]
  rw [←he,signed_homogeneous,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,he]
  exact mul_le_mul_of_nonneg_left (H w hn) (pow_nonneg hr.le k)
theorem shell_line_rad {d:ℕ} (z v:Fin d→ℂ) (hz:∑i,‖z i‖^2=1) (hv:∑i,‖v i‖^2=1) (u:ℂ):
 shellRad (fun i=>z i+u*v i)≤1+‖u‖ := by
  have h1:∑i,‖z i+u*v i‖^2≤∑i,(‖z i‖+‖u‖*‖v i‖)^2:=by
    apply sum_le_sum;intro i _
    gcongr
    simpa [norm_mul] using norm_add_le (z i) (u*v i)
  have hc:∑i,‖z i‖*‖v i‖≤1 := by
    have hs:=sum_le_sum (s:=univ) (fun i (_:i∈(univ:Finset (Fin d)))=>show ‖z i‖*‖v i‖≤(‖z i‖^2+‖v i‖^2)/2 by nlinarith [sq_nonneg (‖z i‖-‖v i‖)])
    rw [←sum_div,sum_add_distrib,hz,hv] at hs;linarith
  have he(i): (‖z i‖+‖u‖*‖v i‖)^2=‖z i‖^2+(2*‖u‖)*(‖z i‖*‖v i‖)+‖u‖^2*‖v i‖^2 := by ring
  simp_rw [he,sum_add_distrib,←mul_sum,hz,hv] at h1
  nlinarith [shellRad_sq (fun i=>z i+u*v i),mul_le_mul_of_nonneg_left hc (by positivity :0≤2*‖u‖),norm_nonneg u,shellRad_nonneg (fun i=>z i+u*v i)]
#print axioms signed_homogeneous
#print axioms shell_line_rad
end
end Flandrin