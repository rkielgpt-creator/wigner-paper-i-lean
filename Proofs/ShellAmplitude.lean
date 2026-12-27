module
public import ShellPoisson

@[expose] public section
namespace Flandrin
open Real
noncomputable section
def shellAmplitude (k:ℕ) (t:ℝ):ℝ:=Real.exp (-t)*Real.sqrt ((2*t)^k/(k.factorial:ℝ))
theorem amplitude_squared (k:ℕ) {t:ℝ} (ht:0≤t):
 shellAmplitude k t ^2=Real.exp (-(2*t))*(2*t)^k/(k.factorial:ℝ) := by
  unfold shellAmplitude;rw [mul_pow,Real.sq_sqrt (by positivity),←Real.exp_natCast_mul]
  push_cast;ring_nf
theorem amplitude_lower_sq {k:ℕ} (hk:0<k) {t:ℝ} (hL:(k:ℝ)≤2*t) (hU:2*t≤(k:ℝ)+Real.sqrt k):
 Real.exp (-2)/Real.sqrt (k:ℝ) ≤ (shellAmplitude k t)^2 := by
  have hp:(0:ℝ)<k:=Nat.cast_pos.mpr hk
  let u:ℝ:=(2*t-(k:ℝ))/k
  have hu:0≤u:=div_nonneg (sub_nonneg.mpr hL) hp.le
  have hu':u≤Real.sqrt k/k:=(div_le_div_iff_of_pos_right hp).mpr (by linarith)
  have hui:0≤Real.sqrt (k:ℝ)/k:=by positivity
  have hsq:u^2≤(Real.sqrt k/k)^2:=by gcongr
  have hsk:(k:ℝ)*u^2≤1 := by
    apply (mul_le_mul_of_nonneg_left hsq hp.le).trans_eq
    rw [div_pow,Real.sq_sqrt hp.le];field_simp
  have harg:(k:ℝ)*(1+u)=2*t := by dsimp [u];field_simp;ring
  have h:=poisson_ratio_window k hk u hu hsk
  rw [harg] at h
  rw [amplitude_squared _ (by linarith : 0≤t)]
  have hpeak:=poisson_peak k hk
  calc Real.exp (-2)/Real.sqrt (k:ℝ)
        =Real.exp (-1)*(Real.exp (-1)/Real.sqrt (k:ℝ)) :=by rw [←mul_div_assoc,←Real.exp_add];norm_num
       _ ≤ Real.exp (-1)*(Real.exp (-(k:ℝ))*(k:ℝ)^k/(k.factorial:ℝ)):=mul_le_mul_of_nonneg_left hpeak (Real.exp_pos _).le
       _ ≤ _ :=by rw [←mul_div_assoc];exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)
#print axioms amplitude_lower_sq
end
end Flandrin