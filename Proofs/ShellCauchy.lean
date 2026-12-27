module
public import ShellRadialBound

@[expose] public section
namespace Flandrin
open Finset Real Complex Metric
noncomputable section
theorem shellRad_zero_imp {d:ℕ} {z:Fin d→ℂ} (h:shellRad z=0):z=0 := by
  have h1:=shellRad_sq z
  rw [h,zero_pow (by decide),eq_comm] at h1
  funext i;change z i=0
  have H:=single_le_sum (s:=(univ:Finset (Fin d))) (f:=fun i=>‖z i‖^2) (fun _ _=>sq_nonneg _) (mem_univ i)
  rw [h1] at H;apply norm_eq_zero.mp;nlinarith [norm_nonneg (z i)]
theorem signed_ball_bound {d k:ℕ} (hk:0<k) {ϵ:(Fin d→ℕ)→ℝ} {B:ℝ} (hB:0≤B)
 (H:∀w:Fin d→ℂ,(∑i,‖w i‖^2)=1 → ‖signedShell k ϵ w‖≤B) (z:Fin d→ℂ):
 ‖signedShell k ϵ z‖≤shellRad z^k*B := by
  rcases eq_or_lt_of_le (shellRad_nonneg z) with he|hp
  · have h0:=shellRad_zero_imp he.symm
    have Hz:=signed_homogeneous ϵ (0:ℂ) z (k:=k)
    simp [Nat.ne_of_gt hk] at Hz
    change signedShell k ϵ (0:Fin d→ℂ)=0 at Hz
    rw [←he,zero_pow (Nat.ne_of_gt hk),zero_mul,h0,Hz,norm_zero]
  · exact signed_global_bound hB H z hp
def signedLine {d:ℕ} (k:ℕ) (ϵ:(Fin d→ℕ)→ℝ) (z v:Fin d→ℂ) (u:ℂ):ℂ:=
 signedShell k ϵ (fun i=>z i+u*v i)
theorem signedLine_diff {d:ℕ} (k:ℕ) (ϵ:(Fin d→ℕ)→ℝ) (z v:Fin d→ℂ):Differentiable ℂ (signedLine k ϵ z v):=by
  unfold signedLine signedShell shellMon;fun_prop
/-- Directional Bernstein inequality at the unit sphere for the actual selected
polynomial. The real Hessian of the normalized angular quotient is estimated
later; this lemma is the complex polynomial part only. -/
theorem signedLine_jets {d k:ℕ} (hk:0<k) {ϵ:(Fin d→ℕ)→ℝ} {B:ℝ} (hB:0≤B)
 (H:∀w:Fin d→ℂ,(∑i,‖w i‖^2)=1 → ‖signedShell k ϵ w‖≤B) (z v:Fin d→ℂ)
 (hz:∑i,‖z i‖^2=1) (hv:∑i,‖v i‖^2=1) (j:ℕ):
 ‖iteratedDeriv j (signedLine k ϵ z v) 0‖≤(j.factorial:ℝ)*Real.exp 1*B*(k:ℝ)^j := by
  have hkp:(0:ℝ)<k:=by exact_mod_cast hk
  have he:(1+(k:ℝ)⁻¹)^k≤Real.exp 1 := by
    have ht:1+(k:ℝ)⁻¹≤Real.exp (k:ℝ)⁻¹ :=by simpa only [add_comm] using Real.add_one_le_exp (k:ℝ)⁻¹
    have hu:=pow_le_pow_left₀ (by positivity :0≤1+(k:ℝ)⁻¹) ht k
    rw [←Real.exp_natCast_mul,mul_inv_cancel₀ hkp.ne'] at hu;exact hu
  have hh (u:ℂ) (hu:u∈sphere (0:ℂ) ((k:ℝ)⁻¹)):
    ‖signedLine k ϵ z v u‖≤Real.exp 1*B := by
    have huu:‖u‖=(k:ℝ)⁻¹:=by simpa [mem_sphere,dist_zero_right] using hu
    have ha:=shell_line_rad z v hz hv u
    rw [huu] at ha
    exact (signed_ball_bound hk hB H _).trans (mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (shellRad_nonneg _) ha k).trans he) hB)
  have hc:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (inv_pos.mpr hkp) (signedLine_diff k ϵ z v).diffContOnCl hh
  simpa only [inv_pow,div_inv_eq_mul,mul_assoc] using hc
#print axioms signedLine_jets
end
end Flandrin