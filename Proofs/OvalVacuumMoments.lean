module
public import OvalVacuumCompression

@[expose] public section

/-! Physical angular integration of a compact radial mask. A profile describes
actual membership on each ray, so dilation transports it by scalar multiplication. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise

/-- Describe the physical mask on each ray, ignoring only the pole. -/
def HasRadialMask (K : Set ℂ) (r : ℝ → ℝ) : Prop :=
  (∀ t, 0 ≤ r t) ∧ ∀ t x : ℝ, 0 < x → (circleMap 0 x t ∈ K ↔ x ≤ r t)

variable {K : Set ℂ} {r : ℝ → ℝ}

theorem HasRadialMask.smul (hr : HasRadialMask K r) {a : ℝ} (ha : 0 < a) :
    HasRadialMask (a • K) (fun t => a * r t) := by
  refine ⟨fun t => mul_nonneg ha.le (hr.1 t), fun t x hx => ?_⟩
  have he : a⁻¹ • circleMap 0 x t = circleMap 0 (a⁻¹*x) t := by
    rw [Complex.real_smul, circleMap_zero,circleMap_zero,Complex.ofReal_mul,mul_assoc]
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ ha.ne', he, hr.2 _ _ (by positivity)]
  exact inv_mul_le_iff₀ ha

theorem HasRadialMask.integral (hr : HasRadialMask K r) (hK : IsCompact K)
    {f : ℂ → ℂ} (hf : Continuous f) :
    (∫ z in K, f z) =
    ∫ t in -π..π, ∫ x in 0..r t, (x : ℂ) * f (circleMap 0 x t) := by
  let F := K.indicator f
  have hi : Integrable F :=
    (integrable_indicator_iff hK.measurableSet).mpr (hf.continuousOn.integrableOn_compact hK)
  let G := fun p : ℝ × ℝ => (p.1 : ℂ) * F (circleMap 0 p.1 p.2)
  have he (p : ℝ × ℝ) : Complex.polarCoord.symm p = circleMap 0 p.1 p.2 := by
    simp [circleMap,Complex.exp_mul_I]
  have hg : IntegrableOn G polarCoord.target := by
    have hm : Measurable F := hf.measurable.indicator hK.measurableSet
    have hm' : Measurable G := by
      unfold G
      exact (Complex.continuous_ofReal.comp continuous_fst).measurable.mul
        (hm.comp (show Continuous (fun p : ℝ × ℝ => circleMap 0 p.1 p.2)
          by unfold circleMap; fun_prop).measurable)
    refine ⟨hm'.aestronglyMeasurable, (hasFiniteIntegral_iff_norm _).2 ?_⟩
    have h := (hasFiniteIntegral_iff_norm _).1 hi.hasFiniteIntegral
    rw [← Complex.lintegral_comp_polarCoord_symm] at h
    refine lt_of_eq_of_lt (setLIntegral_congr_fun polarCoord.open_target.measurableSet ?_) h
    intro p hp
    have hp' : 0 ≤ p.1 := le_of_lt hp.1
    simp [G,he,abs_of_nonneg hp',ENNReal.ofReal_mul hp']
  have h : (∫ p in polarCoord.target, G p) = ∫ z in K, f z := by
    rw [← integral_indicator hK.measurableSet,← Complex.integral_comp_polarCoord_symm]
    simp only [G,F,he,Complex.real_smul]
  unfold IntegrableOn at hg
  rw [polarCoord_target,Measure.volume_eq_prod,← Measure.prod_restrict] at hg h
  rw [← h, integral_prod_symm _ hg,intervalIntegral.integral_of_le (by linarith [pi_pos]),
    integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro t _
  dsimp only
  rw [intervalIntegral.integral_of_le (hr.1 t),← Set.Ioi_inter_Iic,
    ← setIntegral_indicator measurableSet_Iic]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  simp only [G,F,Set.indicator,hr.2 t x hx,mem_Iic]
  split <;> simp

/-- The exact vacuum mass in a disk, in the normalization of localization. -/
private theorem vacuum_ray (t : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    (∫ x in 0..R, (x : ℂ) * cross 1 (circleMap 0 x t) 0 0) =
    ↑((1 - exp (-R^2)) / (2*π)) := by
  let g := fun x : ℝ => -exp (-x^2) / (2*π)
  have hd (x : ℝ) : HasDerivAt g (x * (exp (-x^2)/π)) x := by
    have H := (((((hasDerivAt_id' x).pow 2).neg).exp).neg).div_const (2*π)
    convert H using 1
    simp only [Pi.neg_apply,Pi.pow_apply]
    ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := R) (fun x _ => hd x)
    ((show Continuous (fun x : ℝ => x * (exp (-x^2)/π)) by fun_prop).intervalIntegrable _ _)
  have hval : g R - g 0 = (1-exp (-R^2))/(2*π) := by
    unfold g
    rw [zero_pow (by decide : 2 ≠ 0), neg_zero, exp_zero]
    ring
  rw [← hval,← he,← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : 0 ≤ x := (show x ∈ Icc (0:ℝ) R by rwa [← uIcc_of_le hR]).1
  dsimp only
  rw [cross_vacuum zero_lt_one,norm_circleMap_zero,abs_of_nonneg hx']
  simp

/-- A uniform lower bound on squared radius gives the exact exponential vacuum loss. -/
theorem HasRadialMask.vacuum_loss (hr : HasRadialMask K r) (hK : IsCompact K) (hc : Continuous r)
    {L : ℝ} (hL : ∀ t, L ≤ r t ^ 2) :
    1 - (∫ z in K, cross 1 z 0 0).re ≤ exp (-L) := by
  rw [hr.integral hK (cross_continuous 1 0 0)]
  simp_rw [vacuum_ray _ (hr.1 _)]
  rw [intervalIntegral.integral_ofReal,Complex.ofReal_re]
  have hb : (∫ _ : ℝ in -π..π, (1 - exp (-L))/(2*π)) ≤
      ∫ t in -π..π, (1 - exp (-(r t)^2))/(2*π) := by
    refine intervalIntegral.integral_mono_on (by linarith [pi_pos])
      intervalIntegrable_const (by apply Continuous.intervalIntegrable; fun_prop) ?_
    intro t _
    exact div_le_div_of_nonneg_right (sub_le_sub_left (exp_le_exp.mpr (neg_le_neg (hL t))) _)
      (by positivity)
  rw [intervalIntegral.integral_const,smul_eq_mul,show π - -π = 2*π by ring,
    mul_div_cancel₀ _ (by positivity)] at hb
  linarith

end Wigner.Oval
end

/-! An angular primitive form of the moments in the common moment estimate.
The lower radial primitive avoids integrating polynomials over an unbounded mask. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise

/-- Here d = k + ρ. The weight is the radial part of ξ^k times f'ρ. -/
def radialMomentWeight (k : ℕ) (d u : ℝ) := (√u)^k * exp (k - d*u)

def radialMomentPrimitive (k : ℕ) (d s : ℝ) :=
  ∫ u in 0..s, radialMomentWeight k d u

/-- Angular moment with the derivative moved to the exponential. -/
def primitiveMoment (k : ℕ) (d : ℝ) (s : ℝ → ℝ) : ℂ :=
  -(k : ℂ) / (2*π) * ∫ t in -π..π,
    Complex.exp (t*Complex.I)^k * radialMomentPrimitive k d (s t)

/-- Exactly (2d)^(k/2) exp(-k) d / (k √(k!)). -/
def vacuumMomentFactor (k : ℕ) (d : ℝ) :=
  (√2 * √d)^k * exp (-(k : ℝ)) * d / (k * √(k.factorial : ℝ))

private def radialFactor (k : ℕ) (d : ℝ) :=
  (√2 * √d)^k * exp (-(k : ℝ)) * d / (2 * π * √(k.factorial : ℝ))

private theorem radial_factor_identity (k : ℕ) {d x : ℝ} (hd : 0 < d) (hx : 0 ≤ x) :
    x * (exp (-x^2) / (π * √(k.factorial : ℝ))) * (√2 * x)^k =
    radialFactor k d * (radialMomentWeight k d (x^2/d) * (2*x/d)) := by
  have hp : (√2 * √d)^k * (x/√d)^k = (√2*x)^k := by
    rw [← mul_pow, mul_assoc, mul_div_cancel₀ _ (by positivity)]
  have he : exp (-x^2) = exp (-(k:ℝ)) * exp ((k:ℝ)-x^2) := by
    rw [← exp_add]
    congr 1
    ring
  unfold radialFactor radialMomentWeight
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx, mul_div_cancel₀ _ hd.ne', ← hp, he]
  field_simp

private theorem radial_factor_integral (k : ℕ) (t : ℝ) {R d s : ℝ} (hd : 0 < d)
    (hR : 0 ≤ R) (hs : R^2 = d*s) :
    (∫ x in 0..R, (x : ℂ) * cross 1 (circleMap 0 x t) 0 k) =
      ↑(radialFactor k d) * (Complex.exp (t*Complex.I)^k * radialMomentPrimitive k d s) := by
  have he := intervalIntegral.integral_comp_mul_deriv
    (f := fun x : ℝ => x^2 / d) (f' := fun x => 2*x/d)
    (g := radialMomentWeight k d) (a := 0) (b := R)
    (fun x _ => by simpa using ((hasDerivAt_id' x).pow 2).div_const d)
    (by fun_prop) (by unfold radialMomentWeight; fun_prop)
  rw [hs, mul_div_cancel_left₀ s hd.ne', zero_pow (by decide : 2 ≠ 0), zero_div] at he
  rw [radialMomentPrimitive,← he,← intervalIntegral.integral_ofReal,← mul_assoc,
    ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hR] at hx
  have hk := radial_factor_identity k hd hx.1
  dsimp only
  rw [cross_vacuum zero_lt_one,norm_circleMap_zero,abs_of_nonneg hx.1]
  simp only [phase,circleMap_zero,mul_one,div_one,Function.comp_apply]
  calc
    _ = ↑(x * (exp (-x^2) / (π * √(k.factorial : ℝ))) * (√2 * x)^k) *
          Complex.exp (t*Complex.I)^k := by
      simp only [Complex.ofReal_mul,Complex.ofReal_pow,mul_pow]
      ring
    _ = _ := by
      rw [hk,Complex.ofReal_mul]
      ring

variable {K : Set ℂ} {r s : ℝ → ℝ} {d E : ℝ} {k : ℕ}

/-- Signed compression identity, with d = k + ρ and r² = ds on the dilated mask. -/
theorem HasRadialMask.vacuum_moment (hr : HasRadialMask K r) (hK : IsCompact K)
    (hd : 0 < d) (hs : ∀ t, r t^2 = d * s t) (hk : k ≠ 0) :
    (∫ z in K, cross 1 z 0 k) = -(↑(vacuumMomentFactor k d) * primitiveMoment k d s) := by
  rw [hr.integral hK (cross_continuous 1 0 k)]
  simp_rw [radial_factor_integral k _ hd (hr.1 _) (hs _)]
  rw [intervalIntegral.integral_const_mul,primitiveMoment,radialFactor,vacuumMomentFactor]
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk
  push_cast
  field_simp
  simp only [mul_comm]

/-- Quantitative estimate in the manuscript's primitive coordinates. -/
theorem HasRadialMask.primitive_moment_bound (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hd : 0 < d) (hs : ∀ t, r t^2 = d * s t)
    {l : ℝ} (hl : ∀ t, l ≤ s t) (hk : k ≠ 0)
    (hE : localizationExcess (h := 1) zero_lt_one hK ≤ E) :
    (vacuumMomentFactor k d * ‖primitiveMoment k d s‖)^2 ≤
      (exp (-(d*l)) + E) * (1 + E + √(volume.real K / (2*π))) := by
  have hb := vacuum_compression hK hE hk
  have hf : 0 ≤ vacuumMomentFactor k d := by unfold vacuumMomentFactor; positivity
  rw [hr.vacuum_moment hK hd hs hk,norm_neg,norm_mul,Complex.norm_of_nonneg hf] at hb
  have h0 := ((localizationExcess_le_iff zero_lt_one hK).mp hE).1
  have hv := hr.vacuum_loss hK hc (L := d*l)
    (fun t => (mul_le_mul_of_nonneg_left (hl t) hd.le).trans_eq (hs t).symm)
  exact hb.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

#print axioms HasRadialMask.vacuum_moment
#print axioms HasRadialMask.primitive_moment_bound
/-- Exact dilates from the common moment estimate. The hypotheses include
|ρ| ≤ 1/2 but impose no upper bound on the nonnegative lower radius l. -/
theorem HasRadialMask.primitive_moment_scaled (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) {κ ρ l C : ℝ} (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 ≤ l)
    (hs : ∀ t, l ≤ κ * r t^2) (hk : k ≠ 0)
    (hE : localizationExcess (h := 1) zero_lt_one (hK.smul (√(κ*(k+ρ)))) ≤ C*exp (-l*k)) :
    (vacuumMomentFactor k (k+ρ) * ‖primitiveMoment k (k+ρ) (fun t => κ*r t^2)‖)^2 ≤
      ((exp (l/2)+C) * exp (-l*k)) * (1+C*exp (-l*k)+√(κ*(k+ρ)*volume.real K/(2*π))) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hk)
  have hd : 0 < (k:ℝ)+ρ := by linarith [(abs_le.mp hρ).1]
  have ha : 0 < √(κ*(k+ρ)) := by positivity
  have hval (t : ℝ) : (√(κ*(k+ρ))*r t)^2 = (k+ρ)*(κ*r t^2) := by
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hb := (hr.smul ha).primitive_moment_bound (hK.smul _) (continuous_const.mul hc)
    hd hval hs hk hE
  have hv : volume.real (√(κ*(k+ρ)) • K) = κ*(k+ρ)*volume.real K := by
    rw [measureReal_def, Measure.addHaar_smul_of_nonneg volume ha.le,
      show Module.finrank ℝ ℂ = 2 by rw [Module.finrank_eq_card_basis Complex.basisOneI, Fintype.card_fin],Real.sq_sqrt (by positivity),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
    rfl
  rw [hv] at hb
  have hn := ((localizationExcess_le_iff zero_lt_one (hK.smul _)).mp hE).1
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  rw [add_mul (exp (l/2)),← exp_add]
  exact add_le_add (exp_le_exp.mpr (by nlinarith [(abs_le.mp hρ).1])) le_rfl

#print axioms HasRadialMask.primitive_moment_scaled
end Wigner.Oval
end

/-! Explicit exponential decay of the angular primitive moments.
A one-sided factorial bound suffices. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Wigner.Fock
open scoped Pointwise

private theorem log_factorial_upper {k : ℕ} (hk : 1 ≤ k) :
    log (k.factorial : ℝ) ≤ 1 + (k + 1/2) * log k - k := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    have h := Real.le_log_one_add_of_nonneg (show 0 ≤ 1/(n : ℝ) by positivity)
    rw [show 2*(1/(n:ℝ))/(1/(n:ℝ)+2) = 1/((n:ℝ)+1/2) by field_simp; ring,
      show 1+1/(n:ℝ) = (n+1)/(n:ℝ) by field_simp,Real.log_div (by positivity) hn'.ne'] at h
    have hh := (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1/2)).mp h
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one,Real.log_mul (by positivity)
      (by positivity)]
    linarith only [ih,hh]

/-- Lower control of the exact radial factor, uniform even at negative shift. -/
theorem vacuumMomentFactor_control {k : ℕ} (hk : k ≠ 0) {ρ : ℝ} (hρ : |ρ| ≤ 1/2) :
    1 ≤ vacuumMomentFactor k (k+ρ)^2 * (√k * exp (4 + k*(1-log 2))) := by
  have hn : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hn' : (0:ℝ) < k := by linarith
  have hd : 0 < (k:ℝ)+ρ := by linarith [(abs_le.mp hρ).1]
  have ho : -3 ≤ ((k:ℝ)+2) * (log (k+ρ)-log k) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hd hn')
    rw [Real.log_div hd.ne' hn'.ne',inv_div] at h
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by positivity))
    rw [← div_self hd.ne', ← sub_div, ← mul_div_assoc,le_div_iff₀ hd]
    nlinarith [(abs_le.mp hρ).1]
  have hf : 0 < (k.factorial : ℝ) := by positivity
  have hF : 0 < vacuumMomentFactor k (k+ρ) := by unfold vacuumMomentFactor; positivity
  rw [← Real.log_le_log_iff (by positivity) (by positivity),log_one,
    log_mul (by positivity) (by positivity),log_pow,log_mul (by positivity)
    (by positivity),log_exp,log_sqrt hn'.le]
  unfold vacuumMomentFactor
  rw [log_div (by positivity) (by positivity),log_mul (by positivity) hd.ne',
    log_mul (by positivity) (by positivity),log_exp,log_pow,log_mul (by positivity)
    (by positivity),log_sqrt (by positivity),log_sqrt hd.le,
    log_mul hn'.ne' (by positivity),log_sqrt hf.le]
  norm_num
  linarith only [ho,log_factorial_upper (Nat.one_le_iff_ne_zero.mpr hk)]

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ l C : ℝ} {k : ℕ}

/-- The full k^(1/2) and exponential rate, with explicit uniform constant. -/
theorem HasRadialMask.primitive_moment_decay (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 ≤ l)
    (hs : ∀ t, l ≤ κ * r t^2) (hk : k ≠ 0) (hC : 0 ≤ C)
    (hE : localizationExcess (h := 1) zero_lt_one (hK.smul (√(κ*(k+ρ)))) ≤ C*exp (-l*k)) :
    ‖primitiveMoment k (k+ρ) (fun t => κ*r t^2)‖ ≤
      √((exp (l/2)+C)*(1+C+√(κ*volume.real K/π))*exp 4) *
        √k * exp (-(critical-(1-l)/2)*k) := by
  have hn : (1:ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk
  have hv : 0 ≤ volume.real K := measureReal_nonneg
  have h0 := hr.primitive_moment_scaled hK hc hκ hρ hl hs hk hE
  have hb : 1+C*exp (-l*k)+√(κ*(k+ρ)*volume.real K/(2*π)) ≤
      (1+C+√(κ*volume.real K/π))*√k := by
    have he : exp (-l*k) ≤ 1 := exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hl) (by positivity))
    rw [add_mul]
    refine add_le_add ((add_le_add le_rfl (mul_le_of_le_one_right hC he)).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_sqrt.mpr hn))) ?_
    rw [← sqrt_mul (by positivity)]
    apply sqrt_le_sqrt
    have hd : (k:ℝ)+ρ ≤ 2*k := by linarith [(abs_le.mp hρ).2]
    refine le_trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd hκ.le) hv) (by positivity)) ?_
    exact le_of_eq (by ring)
  let m := ‖primitiveMoment k (k+ρ) (fun t => κ*r t^2)‖
  have hh := h0.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  apply le_of_sq_le_sq _ (by positivity)
  change m^2 ≤ _
  refine le_trans (le_mul_of_one_le_right (sq_nonneg m) (vacuumMomentFactor_control hk hρ)) ?_
  rw [← mul_assoc,← mul_pow, mul_comm m]
  refine (mul_le_mul_of_nonneg_right hh (by positivity)).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  unfold critical
  have he : exp (-l*k) * exp (4+k*(1-log 2)) =
      exp 4 * exp (-(log 2/2-(1-l)/2)*(k:ℝ))^2 := by
    rw [sq, ← Real.exp_add,← Real.exp_add,← Real.exp_add]
    congr 1
    ring
  calc
    _ = (exp (l/2)+C)*(1+C+√(κ*volume.real K/π)) *
        (√k)^2 * (exp (-l*k)*exp (4+k*(1-log 2))) := by ring
    _ = _ := by rw [he,Real.sq_sqrt (by positivity)]; ring

#print axioms vacuumMomentFactor_control
#print axioms HasRadialMask.primitive_moment_decay
end Wigner.Oval
end
