module
public import CarrierJets
public import TorusFiber
public import ShellPeakScale
public import EntireRealJets

@[expose] public section
namespace Flandrin
open Real Complex Finset
noncomputable section
theorem cCarrier_sphere_cap {d k:ℕ}(hk:0<k){B ρ:ℝ}
 (ϵ:(Fin d→ℕ)→ℝ) (hB:0≤B)
 (H:∀w:Fin d→ℂ,(∑i,‖w i‖^2)=1 → ‖signedShell k ϵ w‖≤B)
 (hρ:0<ρ)(hkr:(k:ℝ)=2*ρ^2)(z:Fin d→ℂ):‖cCarrier ρ k ϵ z‖≤B :=by
  let r:=shellRad z
  have hr:0≤r:=shellRad_nonneg z
  have hh:=signed_ball_bound hk hB H z
  have hcap:Real.exp (ρ^2-r^2)*(r/ρ)^k ≤1 :=by
    rcases eq_or_lt_of_le hr with he|hp
    · simp [←he,Nat.ne_of_gt hk]
    · have hl:=compensated_line_log (r:=r) (δ:=0) hρ hr (le_refl _) (by linarith)
      simp only [mul_zero,add_zero,zero_pow (by decide:2≠0),zero_add] at hl
      rw [←hkr] at hl
      have he:=Real.exp_le_exp.mpr hl
      rw [Real.exp_add,Real.exp_natCast_mul,Real.exp_log (div_pos hp hρ),Real.exp_zero] at he
      exact he
  unfold cCarrier
  rw [norm_mul,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  apply (mul_le_mul_of_nonneg_left hh (by positivity)).trans
  change ρ⁻¹^k*Real.exp (ρ^2-r^2)*(r^k*B)≤B
  calc _= (Real.exp (ρ^2-r^2)*(r/ρ)^k)*B :=by rw [div_eq_mul_inv,mul_pow];ring
       _≤1*B:=mul_le_mul_of_nonneg_right hcap hB
       _=B:=one_mul _
theorem physical_cCarrier {d k:ℕ}(ϵ:(Fin d→ℕ)→ℝ)(x:PhaseX d):
 (cCarrier (Real.sqrt ((k:ℝ)/2)) k ϵ (phaseZ x)).re =
 shellD k*Real.exp (-(roundEnergy x))*(signedShell k ϵ (phaseZ x)).re :=by
  unfold cCarrier shellD
  rw [shellRad_sq,phaseZ_sq,Real.sq_sqrt (by positivity),Real.exp_sub,Real.exp_neg]
  rw [←Complex.ofReal_inv,←Complex.ofReal_pow,←Complex.ofReal_mul]
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  simp only [inv_pow,div_eq_mul_inv];ring
#print axioms cCarrier_sphere_cap
#print axioms physical_cCarrier
end
end Flandrin