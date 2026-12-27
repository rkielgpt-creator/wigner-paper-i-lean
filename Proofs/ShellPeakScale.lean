module
public import ShellAmplitude
public import ScaledRadial
public import PhysicalProfile

@[expose] public section
namespace Flandrin
open Real Finset
noncomputable section
def shellD (k:ℕ):ℝ:=Real.exp ((k:ℝ)/2)/(Real.sqrt ((k:ℝ)/2))^k
theorem shellD_pos {k:ℕ} (hk:0<k):0<shellD k:=by
  have hp:0<(k:ℝ):=by exact_mod_cast hk
  unfold shellD;positivity
theorem shellD_sq_gaussian {k:ℕ} (hk:0<k) (t:ℝ):
 shellD k^2*Real.exp (-(2*t))*t^k=scaledRadial k t :=by
  have hp:0<(k:ℝ):=by exact_mod_cast hk
  unfold shellD scaledRadial
  rw [div_pow,←pow_mul,show k*2=2*k by omega,pow_mul,Real.sq_sqrt (by positivity),←Real.exp_natCast_mul,Real.exp_sub,Real.exp_neg]
  push_cast;ring_nf
  field_simp <;> ring
theorem scale_peak {d k:ℕ} (hk:0<k):crossScale d k / shellD k=
 Real.pi⁻¹^d*shellAmplitude k ((k:ℝ)/2)*(Real.sqrt ((degreeShell d k).card:ℝ))⁻¹ :=by
  have hp:0<(k:ℝ):=by exact_mod_cast hk
  have h:Real.sqrt ((2:ℝ)^k/(k.factorial:ℝ))*(Real.sqrt ((k:ℝ)/2))^k=
      Real.sqrt ((2*((k:ℝ)/2))^k/(k.factorial:ℝ)):=by
    have h2:(Real.sqrt ((k:ℝ)/2)^k)^2=((k:ℝ)/2)^k :=by rw [←pow_mul,Nat.mul_comm,pow_mul,Real.sq_sqrt (by positivity)]
    have h3:=Real.sq_sqrt (show 0≤(2:ℝ)^k/(k.factorial:ℝ) by positivity)
    have h4:=Real.sq_sqrt (show 0≤(2*((k:ℝ)/2))^k/(k.factorial:ℝ) by positivity)
    apply sq_eq_sq₀ (by positivity) (by positivity) |>.mp
    rw [mul_pow,h2,h3,h4,mul_pow];ring
  unfold crossScale shellD shellAmplitude
  rw [Real.exp_neg,div_div_eq_mul_div,div_eq_mul_inv,←h];ring
#print axioms shellD_sq_gaussian
#print axioms scale_peak
end
end Flandrin