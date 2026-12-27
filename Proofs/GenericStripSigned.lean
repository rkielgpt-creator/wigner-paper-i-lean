module
public import GenericStripGrowth

@[expose] public section

noncomputable section
namespace Wigner.Oval
open Real Set MeasureTheory Wigner.Fock Wigner.Strip.Generic

private theorem gamma_factor_identity {k : ℕ} (hk : 0 < k) :
    (√2 ^ k / √(k.factorial : ℝ)) * gammaDensity k k = vacuumMomentFactor k k := by
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold gammaDensity vacuumMomentFactor
  have hp : √(k : ℝ)^k = (k:ℝ) ^ ((k:ℝ)/2) := by
    rw [sqrt_eq_rpow, ← Real.rpow_mul_natCast hkR.le]
    congr 1
    ring
  rw [mul_pow,hp]
  field_simp


private theorem generic_weight_rescale {k : ℕ} {m : ℝ} (r : ℝ → ℝ) :
    angularMean (fun t => exp (-((k : ℝ)/m^2*r t^2))) =
      exp (-(k : ℝ)) * angularMean (fun t => exp (-(k:ℝ)*(r t^2/m^2-1))) := by
  unfold angularMean
  rw [← mul_div_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [← exp_add]
  congr 1
  ring

/-- Growth of the signed Gamma entry forces positive physical excess for the selected sign.
The compact mask can be any realization with the stated area estimate. -/
theorem HasRadialMask.generic_selected_sign_excess {k : ℕ} (hk : 0 < k)
    {m M B c d z δ₀ loss₀ : ℝ} {r : ℝ → ℝ} {K : Set ℂ}
    (hm : 0 < m) (hB : 0 < B) (hc : 0 < c) (hd : 0 < d)
    (hK : IsCompact K) (hrc : Continuous r) (hper : Function.Periodic r (2*π))
    (hr : ∀ t, m ≤ r t ∧ r t ≤ M) :
    let T := (k : ℝ)/m^2
    let η := genericAmplitude k
    let δ := 2*T*m*η
    let I := angularMean (fun t => exp (-(k : ℝ)*(r t^2/m^2-1)))
    |z| ≤ η → δ ≤ δ₀ → 2*T*M*η ≤ loss₀ →
    c / √(k : ℝ) ≤ I →
    (δ * exp (-δ) * gammaDensity k k) * (d*I) / 2 ≤ |angularGamma k r T z| →
    1 + √(volume.real K/(2*π)) ≤ B*√(k : ℝ) →
    B*m^2*exp (4+loss₀+2*δ₀) < c*d^2*(k:ℝ)^(1/4:ℝ) →
    HasRadialMask K (fun t => √T*(r t + z*cos ((k:ℝ)*t))) →
    0 < localizationExcess (h := 1) zero_lt_one hK := by
  intro T η δ I hz hδ hL hmI hΓ harea hg hmask
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  have hI : 0 < I := (div_pos hc (sqrt_pos.2 hkR)).trans_le hmI
  have hlarge : B*m^2*exp (4+2*T*M*η+2*δ) < c*d^2*(k:ℝ)^(1/4:ℝ) := by
    refine lt_of_le_of_lt ?_ hg
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)
  have hs := generic_perturbation_scalar_growth hk hm hB hI hd hmI hlarge
  let F := √2 ^ k / √(k.factorial : ℝ)
  have hF : 0 ≤ F := by unfold F; positivity
  have hraw := mul_le_mul_of_nonneg_left hΓ hF
  have hraw' : vacuumMomentFactor k k * ((k:ℝ)*η/m*d*I*exp (-δ)) ≤
      F * |angularGamma k r T z| := by
    refine le_trans ?_ hraw
    rw [show vacuumMomentFactor k k = F * gammaDensity k k from (gamma_factor_identity hk).symm]
    have hδ' : δ = 2*(k:ℝ)*η/m := by
      unfold δ T
      field_simp
    rw [hδ']
    ring_nf
    exact le_rfl
  have hval : 0 ≤ vacuumMomentFactor k k * ((k:ℝ)*η/m*d*I*exp (-δ)) := by
    unfold η vacuumMomentFactor genericAmplitude
    positivity
  have hsquared := pow_le_pow_left₀ hval hraw' 2
  refine hmask.generic_positive_excess hK hrc hper hk.ne' (by unfold T; positivity) hz
    (fun t => ⟨hm.le.trans (hr t).1,(hr t).2⟩) ?_
  change exp (2*T*M*η) * angularMean (fun t => exp (-(T*r t^2))) *
      (1 + √(volume.real K/(2*π))) < (F * |angularGamma k r T z|)^2
  rw [generic_weight_rescale r]
  exact (mul_le_mul_of_nonneg_left harea (by positivity)).trans_lt (hs.trans_le hsquared)

#print axioms HasRadialMask.generic_selected_sign_excess

end Wigner.Oval
