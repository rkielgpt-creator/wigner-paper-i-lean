module
public import RadialJets
public import CompensatedGaussian

@[expose] public section
namespace Flandrin
open Complex Real Finset Metric
noncomputable section
def cLineExponent {d:ℕ}(ρ:ℝ)(z v:Fin d→ℂ)(u:ℂ):ℂ:=
 ((ρ^2-(shellRad z)^2:ℝ):ℂ)-(2*(rvPair z v):ℝ)*u-u^2
def cCarrierLine {d:ℕ}(ρ:ℝ)(k:ℕ)(ϵ:(Fin d→ℕ)→ℝ)(z v:Fin d→ℂ)(u:ℂ):ℂ:=
 ((ρ:ℂ)⁻¹)^k*Complex.exp (cLineExponent ρ z v u)*signedLine k ϵ z v u
def cCarrier {d:ℕ}(ρ:ℝ)(k:ℕ)(ϵ:(Fin d→ℕ)→ℝ)(z:Fin d→ℂ):ℂ:=
 ((ρ:ℂ)⁻¹)^k*(Real.exp (ρ^2-shellRad z^2):ℂ)*signedShell k ϵ z
theorem cLine_real {d k:ℕ} (ρ:ℝ) (ϵ:(Fin d→ℕ)→ℝ) (z v:Fin d→ℂ)
 (hv:∑i,‖v i‖^2=1) (s:ℝ):
 cCarrierLine ρ k ϵ z v (s:ℂ)=cCarrier ρ k ϵ (fun i=>z i+(s:ℂ)*v i) := by
  unfold cCarrierLine cCarrier signedLine
  rw [radius_real_line_identity z v hv]
  congr 2
  rw [Complex.ofReal_exp]
  congr 1;unfold cLineExponent;push_cast;ring
theorem cLine_re_bound {d:ℕ} (ρ:ℝ)(z v:Fin d→ℂ) (hv:∑i,‖v i‖^2=1)(u:ℂ):
 (cLineExponent ρ z v u).re ≤ ρ^2-shellRad z^2+2*shellRad z*‖u‖+‖u‖^2 := by
  have h1:=neg_abs_le ((rvPair z v)*u.re)
  rw [abs_mul] at h1
  have h2:=mul_le_mul (phase_pair_bound z v hv) (Complex.abs_re_le_norm u) (abs_nonneg _) (shellRad_nonneg z)
  have h3:=neg_abs_le (u^2).re
  have h4:=Complex.abs_re_le_norm (u^2)
  rw [norm_pow] at h4
  unfold cLineExponent
  simp only [sub_re,ofReal_re,mul_re,ofReal_im,zero_mul,sub_zero]
  linarith
theorem cLine_sphere_bound {d k:ℕ} (hk:0<k) {ϵ:(Fin d→ℕ)→ℝ} {B ρ:ℝ} (hB:0≤B)
 (H:∀w:Fin d→ℂ,(∑i,‖w i‖^2)=1 → ‖signedShell k ϵ w‖≤B) (hρ:1≤ρ) (hkr:(k:ℝ)=2*ρ^2)
 (z v:Fin d→ℂ) (hv:∑i,‖v i‖^2=1)(u:ℂ)(hu:‖u‖=ρ⁻¹):
 ‖cCarrierLine ρ k ϵ z v u‖≤Real.exp 8*B := by
  have hr:0<ρ:=by linarith
  have he:=Real.exp_le_exp.mpr (cLine_re_bound ρ z v hv u)
  have hp: ‖signedLine k ϵ z v u‖≤(shellRad z+‖u‖)^k*B :=
    (signed_ball_bound hk hB H _).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (shellRad_nonneg _) (radius_affine z v hv u) k) hB)
  unfold cCarrierLine
  rw [norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,Complex.norm_exp]
  calc
    _ ≤ (ρ⁻¹^k*Real.exp (ρ^2-shellRad z^2+2*shellRad z*‖u‖+‖u‖^2))*((shellRad z+‖u‖)^k*B) :=by gcongr
    _ = Real.exp (ρ^2-shellRad z^2+2*shellRad z*‖u‖+‖u‖^2)*((shellRad z+‖u‖)/ρ)^k*B :=by rw [div_eq_mul_inv,mul_pow];ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (compensated_line_constant hρ hkr (shellRad_nonneg _) (hu ▸ inv_pos.mpr hr) hu.le) hB
theorem cCarrier_jets {d k:ℕ} (hk:0<k) {ϵ:(Fin d→ℕ)→ℝ} {B ρ:ℝ} (hB:0≤B)
 (H:∀w:Fin d→ℂ,(∑i,‖w i‖^2)=1 → ‖signedShell k ϵ w‖≤B) (hρ:1≤ρ) (hkr:(k:ℝ)=2*ρ^2)
 (z v:Fin d→ℂ) (hv:∑i,‖v i‖^2=1)(j:ℕ):
 ‖iteratedDeriv j (cCarrierLine ρ k ϵ z v) 0‖≤(j.factorial:ℝ)*Real.exp 8*B*ρ^j := by
  have hd:Differentiable ℂ (cCarrierLine ρ k ϵ z v):=by
    unfold cCarrierLine cLineExponent
    exact Differentiable.mul (by fun_prop) (signedLine_diff _ _ _ _)
  have Hf (u:ℂ) (hu:u∈sphere (0:ℂ) ρ⁻¹):‖cCarrierLine ρ k ϵ z v u‖≤Real.exp 8*B :=
    cLine_sphere_bound hk hB H hρ hkr z v hv u (by simpa [mem_sphere,dist_zero_right] using hu)
  have hh:=Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j (inv_pos.mpr (show 0<ρ by linarith)) hd.diffContOnCl Hf
  simpa only [inv_pow,div_inv_eq_mul,mul_assoc] using hh
#print axioms cLine_real
#print axioms cCarrier_jets
end
end Flandrin