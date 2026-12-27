module
public import OpposingWideQuadratic

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Set Flandrin.OpposingCutoff Flandrin.OpposingCutoff.Small
open scoped Real

theorem chart_freq {R : ℝ} (hR : 0 < R) (q z : ℝ) :
    frequency (1/R) (q*z)*R = 1 + ((R*q*z:ℝ):ℂ)*Complex.I := by
  unfold frequency
  push_cast
  have h : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp

theorem freq_reciprocal (a z : ℝ) :
    (frequency a z)⁻¹ = ((a:ℂ)-z*Complex.I) / ((a^2+z^2:ℝ):ℂ) := by
  rw [div_eq_mul_inv,← Complex.ofReal_inv]
  have freq_re : (frequency a z).re = a := by simp [frequency]
  have freq_im : (frequency a z).im = z := by simp [frequency]
  have frequency_normSq : Complex.normSq (frequency a z) = a^2+z^2 := by
    rw [Complex.normSq_apply,freq_re,freq_im]
    ring
  apply Complex.ext
  · simp only [Complex.inv_re,Complex.mul_re,Complex.sub_re,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,frequency_normSq,freq_re]
    ring
  · simp only [Complex.inv_im,Complex.mul_im,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,frequency_normSq,freq_im]
    ring

theorem chart_inverse {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (z : ℝ) :
    (frequency (1/R) (q*z))⁻¹ * ((R*q^2:ℝ):ℂ) =
      (1-((R*q*z:ℝ):ℂ)*Complex.I) / ((((R*q)⁻¹)^2+z^2:ℝ):ℂ) := by
  have h : (q:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hr : (R:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have he : frequency (1/R) (q*z) = (q:ℂ)*frequency ((R*q)⁻¹) z := by
    unfold frequency
    push_cast
    field_simp
  rw [he,mul_inv_rev,freq_reciprocal]
  have haux : (((R*q)⁻¹:ℝ):ℂ) * ((R*q:ℝ):ℂ) = 1 := by
    rw [← Complex.ofReal_mul,inv_mul_cancel₀ (mul_pos hR hq).ne',Complex.ofReal_one]
  rw [mul_assoc,show (q:ℂ)⁻¹ * ((R*q^2:ℝ):ℂ) = ((R*q:ℝ):ℂ) by push_cast; field_simp,
    div_mul_eq_mul_div,sub_mul,haux]
  push_cast
  ring

#print axioms chart_freq
#print axioms freq_reciprocal
#print axioms chart_inverse
end Wigner.Opposing.Tube.Wide
