module
public import GenericStripCompression

@[expose] public section

noncomputable section
namespace Wigner.Oval
open Real Filter Topology

def genericAmplitude (k : ℕ) : ℝ :=
  (k : ℝ) ^ (-(1/8 : ℝ)) * exp (-(k:ℝ)*log 2/2)

private theorem generic_amp_sq {k : ℕ} (hk : 0 < k) :
    (k : ℝ) * genericAmplitude k ^ 2 =
      (k : ℝ) ^ (3/4 : ℝ) * exp (-(k:ℝ)*log 2) := by
  have h₀ : (0:ℝ) ≤ k := by positivity
  have h₁ : (0:ℝ) < k := by exact_mod_cast hk
  unfold genericAmplitude
  rw [mul_pow, ← Real.rpow_mul_natCast h₀, ← Real.exp_natCast_mul]
  push_cast
  rw [show (2:ℝ)*(-(k:ℝ)*log 2/2) = -(k:ℝ)*log 2 by ring, ← mul_assoc]
  have he : (k:ℝ) * (k:ℝ)^ (-(1/8:ℝ)*2) = (k:ℝ)^(3/4:ℝ) := calc
    _ = (k:ℝ)^(1:ℝ) * (k:ℝ)^ (-(1/8:ℝ)*2) := by rw [Real.rpow_one]
    _ = _ := by rw [← Real.rpow_add h₁]; norm_num
  rw [he]

/-- The strict comparison from the exact vacuum cross factor and angular mass. -/
theorem generic_perturbation_scalar_growth {k : ℕ} (hk : 0 < k)
    {m B c d I δ loss : ℝ} (hm : 0 < m) (hB : 0 < B) (hI : 0 < I)
    (hd : 0 < d) (hmass : c / √(k:ℝ) ≤ I)
    (hlarge : B*m^2*exp (4+loss+2*δ) < c*d^2*(k:ℝ)^(1/4:ℝ)) :
    exp loss * (exp (-(k:ℝ))*I) * (B*√(k:ℝ)) <
      (vacuumMomentFactor k k * ((k:ℝ)*genericAmplitude k/m*d*I*exp (-δ)))^2 := by
  let F := vacuumMomentFactor k k
  let D := exp loss * (exp (-(k:ℝ))*I) * (B*√(k:ℝ))
  let L := B*m^2*exp (4+loss+2*δ)
  let A := F^2 * (√(k:ℝ)*exp (4+(k:ℝ)*(1-log 2)))
  have hkR : 0 < (k:ℝ) := by exact_mod_cast hk
  have hD : 0 < D := by unfold D; positivity
  have hL : 0 < L := by unfold L; positivity
  have hA : 1 ≤ A := by
    simpa only [A,F,add_zero] using
      (vacuumMomentFactor_control hk.ne' (ρ := 0) (by norm_num))
  have hpow : (k:ℝ)^(1/4:ℝ)*√(k:ℝ)=(k:ℝ)^(3/4:ℝ) := by
    rw [sqrt_eq_rpow, ← Real.rpow_add hkR]
    norm_num
  have hI' : c ≤ I*√(k:ℝ) := (div_le_iff₀ (by positivity)).mp hmass
  have hmid : c*d^2*(k:ℝ)^(1/4:ℝ) ≤ d^2*I*(k:ℝ)^(3/4:ℝ) := by
    rw [← hpow]
    nlinarith only [mul_le_mul_of_nonneg_right hI'
      (show 0 ≤ d^2*(k:ℝ)^(1/4:ℝ) by positivity)]
  have ht : L < A*(d^2*I*(k:ℝ)^(3/4:ℝ)) := by
    refine hlarge.trans_le (hmid.trans ?_)
    exact le_mul_of_one_le_left (by positivity) hA
  change D < (F*((k:ℝ)*genericAmplitude k/m*d*I*exp (-δ)))^2
  apply lt_of_mul_lt_mul_right _ hL.le
  calc
    D*L < D*(A*(d^2*I*(k:ℝ)^(3/4:ℝ))) := mul_lt_mul_of_pos_left ht hD
    _ = (F*((k:ℝ)*genericAmplitude k/m*d*I*exp (-δ)))^2*L := by
      have hE : exp loss * exp (-(k:ℝ)) * exp (4+(k:ℝ)*(1-log 2)) =
          exp (4+loss) * exp (-(k:ℝ)*log 2) := by
        simp_rw [← exp_add]
        congr 1
        ring
      have hED : (exp (-δ))^2 * exp (4+loss+2*δ) = exp (4+loss) := by
        rw [← exp_natCast_mul, ← exp_add]
        congr 1
        push_cast
        ring
      have hS : (√(k:ℝ))^2 = k := sq_sqrt hkR.le
      have hq : (k:ℝ)*(k:ℝ)^(3/4:ℝ)*exp (-(k:ℝ)*log 2) =
          ((k:ℝ)*genericAmplitude k)^2 := by
        rw [mul_assoc, ← generic_amp_sq hk, mul_pow]
        ring
      unfold D L A
      calc
        _ = (F^2*B*d^2*I^2) * ((√(k:ℝ))^2 *
            ((k:ℝ)^(3/4:ℝ) * (exp loss * exp (-(k:ℝ)) *
              exp (4+(k:ℝ)*(1-log 2))))) := by ring
        _ = _ := by
          rw [hE,hS,show (k:ℝ)*((k:ℝ)^(3/4:ℝ)*
            (exp (4+loss)*exp (-(k:ℝ)*log 2))) =
            exp (4+loss)*((k:ℝ)*(k:ℝ)^(3/4:ℝ)*exp (-(k:ℝ)*log 2)) by ring,
            hq, ← hED]
          field_simp


/-- Every fixed derivative scale of the high-frequency perturbation vanishes. -/
theorem generic_scaled_amplitude_tendsto (r : ℝ) :
    Tendsto (fun k : ℕ => (k : ℝ)^r * genericAmplitude k) atTop (𝓝 0) := by
  have hb : 0 < log 2 / 2 := div_pos (log_pos (by norm_num)) (by norm_num)
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (r - 1/8) (log 2 / 2) hb).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with k hk
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  change (k:ℝ) ^ (r - 1/8) * exp (-(log 2/2)*(k:ℝ)) =
    (k:ℝ)^r * genericAmplitude k
  unfold genericAmplitude
  rw [← mul_assoc, ← Real.rpow_add hkR]
  congr 1
  congr 1
  ring

/-- The large-mode scalar inequality eventually holds for fixed positive mass and cross constants. -/
theorem generic_perturbation_eventually_large {m B c d δ loss : ℝ} (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop,
      B*m^2*exp (4+loss+2*δ) < c*d^2*(k:ℝ)^(1/4:ℝ) := by
  have hcd : 0 < c*d^2 := by positivity
  have hf := (tendsto_rpow_atTop (show 0 < (1/4:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [hf.eventually_gt_atTop (B*m^2*exp (4+loss+2*δ)/(c*d^2))] with k hk
  exact (div_lt_iff₀' hcd).mp hk

#print axioms generic_scaled_amplitude_tendsto
#print axioms generic_perturbation_eventually_large
#print axioms generic_perturbation_scalar_growth
end Wigner.Oval
