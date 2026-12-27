module
public import ShellCauchy

@[expose] public section
namespace Flandrin
open Finset Real Complex
open scoped ComplexConjugate
noncomputable section
def rvPair {d:ℕ} (z v:Fin d→ℂ):ℝ:=(∑i,z i*conj (v i)).re
theorem shell_cs_unit {d:ℕ} (z v:Fin d→ℂ) (hv:∑i,‖v i‖^2=1):
 ∑i,‖z i‖*‖v i‖≤shellRad z :=by
  have H:=Finset.sum_mul_sq_le_sq_mul_sq univ (fun i=>‖z i‖) (fun i=>‖v i‖)
  rw [hv,mul_one,←shellRad_sq] at H
  nlinarith [shellRad_nonneg z,Finset.sum_nonneg (s:=univ) (fun i (_:i∈(univ:Finset (Fin d)))=>mul_nonneg (norm_nonneg (z i)) (norm_nonneg (v i)))]
theorem phase_pair_bound {d:ℕ} (z v:Fin d→ℂ) (hv:∑i,‖v i‖^2=1):
 |rvPair z v|≤shellRad z :=by
  apply (Complex.abs_re_le_norm _).trans;apply (norm_sum_le _ _).trans
  simpa only [norm_mul,norm_conj] using shell_cs_unit z v hv
theorem radius_affine {d:ℕ} (z v:Fin d→ℂ) (hv:∑i,‖v i‖^2=1) (u:ℂ):
 shellRad (fun i=>z i+u*v i)≤shellRad z+‖u‖ := by
  have h1:∑i,‖z i+u*v i‖^2≤∑i,(‖z i‖+‖u‖*‖v i‖)^2:=by
    apply sum_le_sum;intro i _;gcongr;simpa [norm_mul] using norm_add_le (z i) (u*v i)
  have he(i): (‖z i‖+‖u‖*‖v i‖)^2=‖z i‖^2+(2*‖u‖)*(‖z i‖*‖v i‖)+‖u‖^2*‖v i‖^2 := by ring
  simp_rw [he,sum_add_distrib,←mul_sum,hv,mul_one] at h1
  rw [←shellRad_sq z] at h1
  nlinarith [shellRad_sq (fun i=>z i+u*v i),mul_le_mul_of_nonneg_left (shell_cs_unit z v hv) (by positivity :0≤2*‖u‖),norm_nonneg u,shellRad_nonneg z,shellRad_nonneg (fun i=>z i+u*v i)]
theorem radius_real_line_identity {d:ℕ} (z v:Fin d→ℂ) (hv:∑i,‖v i‖^2=1) (s:ℝ):
 (shellRad (fun i=>z i+(s:ℂ)*v i))^2 = (shellRad z)^2+2*s*rvPair z v+s^2 :=by
  have he(i):‖z i+(s:ℂ)*v i‖^2=‖z i‖^2+2*s*(z i*conj (v i)).re+s^2*‖v i‖^2 :=by
    simp only [←Complex.normSq_eq_norm_sq,Complex.normSq_apply,add_re,add_im,mul_re,mul_im,conj_re,conj_im,ofReal_re,ofReal_im];ring
  rw [shellRad_sq];simp_rw [he,sum_add_distrib,←mul_sum,hv,mul_one,←Complex.re_sum];rw [shellRad_sq];rfl
#print axioms radius_affine
#print axioms radius_real_line_identity
end
end Flandrin