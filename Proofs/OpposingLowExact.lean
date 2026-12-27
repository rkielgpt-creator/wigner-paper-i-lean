module
public import OpposingLowScale
public import OpposingLowPhysical

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low
open MeasureTheory Real Set Filter Wigner.Opposing.Tube Local
open scoped ContDiff Interval Topology

open Flandrin.OpposingCutoff
variable {s : Params} {e β z δ L : ℝ}

theorem frequency_scale (σ q z : ℝ) (hq : 0 < q) :
    frequency σ (q*z) = (q:ℂ)*frequency (σ/q) z := by
  unfold frequency
  push_cast
  have hq' := Complex.ofReal_ne_zero.mpr hq.ne'
  field_simp [hq']

theorem reciprocal_exact {σ τ q z η g t : ℝ} (hb : 0 < β) (hq : 0 < q) (hz : 0 < z)
    (he : 0 < η) (ht : τ = q*z) (hg : gamma β τ t = η*g) :
    (η:ℂ) / coeffC β (frequency σ τ) t =
      -2*frequency (σ/q) z*(mix (σ/q) (σ/η) z g)⁻¹ := by
  subst τ
  rw [mixed_detuning_exact hb.ne' (mul_pos hq hz).ne',hg,frequency_scale σ q z hq]
  have hq' := Complex.ofReal_ne_zero.mpr hq.ne'
  have he' := Complex.ofReal_ne_zero.mpr he.ne'
  have hx : (σ:ℂ)^2 + 2*Complex.I*(σ:ℂ)*((q*z:ℝ):ℂ) + 2*((q*z:ℝ):ℂ)*((η*g:ℝ):ℂ) =
      (q:ℂ)*(η:ℂ)*mix (σ/q) (σ/η) z g := by
    unfold mix
    push_cast
    field_simp [hq',he']
  rw [hx]
  simp only [div_eq_mul_inv]
  field_simp [hq',he']

theorem radius_exp (hR : 0 < s.R) :
    Complex.exp (frequency (1/s.R) (s.q*z)*(s.R:ℂ)) =
      Complex.exp 1 * wave (s.lambda*z) := by
  rw [wave,← Complex.exp_add]
  congr 1
  unfold Params.lambda frequency
  push_cast
  have hr := Complex.ofReal_ne_zero.mpr hR.ne'
  field_simp [hr]

theorem Params.scaled_s (s : Params) (hq : 0 < s.q) (z : ℝ) :
    sFreq (s.args,z) = frequency (1/s.R) (s.q*z) := by
  change frequency (s.q*((1/s.R)/s.q)) (s.q*z) = _
  rw [mul_div_cancel₀ _ hq.ne']

theorem spectator_exact (e : ℝ) (j : ℕ) (hR : 0 < s.R) (hq : 0 < s.q) (z : ℝ) :
    tubeWeight e (1/s.R) (s.q*z) (s.time (shearB e) z) s.R j =
    spectator e j (s.args,z) * wave (s.lambda*z) := by
  unfold tubeWeight spectator wDelta wDen
  rw [radius_exp hR,s.scaled_s hq]
  change _ = _ * (((Real.pi:ℂ) * Wigner.Opposing.Tube.denominator e _
    (s.time (shearB e) z))⁻¹) * _
  simp only [weightTime,Params.time,Params.args,div_eq_mul_inv]
  ring

theorem jacobian_exact (h : Shell δ L s) (β z : ℝ) :
    (((4*β*s.q^2*z/s.time β z:ℝ):ℂ) *
      ((4:ℂ)*Real.pi*β*frequency (1/s.R) (s.q*z))^(-2:ℤ)) =
      jacobian β (s.args,z) := by
  rw [frequency_scale _ s.q z h.q]
  have hq := Complex.ofReal_ne_zero.mpr h.q.ne'
  unfold jacobian omega
  change _ = 4*(β:ℂ)*(z:ℂ)*((s.time β z:ℂ))⁻¹ *
      (((4:ℂ)*Real.pi*β*frequency ((1/s.R)/s.q) z)^2)⁻¹
  push_cast
  rw [zpow_neg,zpow_ofNat]
  simp only [mul_pow,div_eq_mul_inv]
  field_simp [hq]

end Flandrin.OpposingTemporal.Stationary.Low
