module
public import ShellPoisson
public import CompensatedGaussian

@[expose] public section
namespace Flandrin
open Real
noncomputable section
def scaledRadial (k:ℕ)(t:ℝ):ℝ:=
 Real.exp ((k:ℝ)-2*t)*(2*t/(k:ℝ))^k
theorem scaledRadial_window {k:ℕ} (hk:0<k) {t:ℝ} (hL:(k:ℝ)≤2*t) (hU:2*t≤(k:ℝ)+Real.sqrt k):
 Real.exp (-1)≤scaledRadial k t :=by
  have hp:(0:ℝ)<k:=by exact_mod_cast hk
  let u:ℝ:=(2*t-(k:ℝ))/k
  have hu:0≤u:=div_nonneg (sub_nonneg.mpr hL) hp.le
  have hu':u≤Real.sqrt k/k:=(div_le_div_iff_of_pos_right hp).mpr (by linarith)
  have hs:u^2≤(Real.sqrt k/k)^2:=by gcongr
  have hsk:(k:ℝ)*u^2≤1:=by
    apply (mul_le_mul_of_nonneg_left hs hp.le).trans_eq;rw [div_pow,Real.sq_sqrt hp.le];field_simp
  have harg:(k:ℝ)*(1+u)=2*t:=by dsimp [u];field_simp;ring
  have h:=poisson_ratio_window k hk u hu hsk
  rw [harg] at h
  let C:=Real.exp (-(k:ℝ))*(k:ℝ)^k
  have hC:0<C:=by dsimp [C];positivity
  have H: scaledRadial k t*C=Real.exp (-(2*t))*(2*t)^k:=by
    dsimp [C,scaledRadial]
    rw [div_pow,Real.exp_sub,Real.exp_neg,Real.exp_neg]
    field_simp
  apply (mul_le_mul_iff_left₀ hC).mp
  rw [H]
  exact h
#print axioms scaledRadial_window
end
end Flandrin