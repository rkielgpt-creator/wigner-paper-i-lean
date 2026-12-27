module
public import OvalVacuumMoments

@[expose] public section

/-! The derivative form of the angular moment. The periodic integration by
parts is proved directly by dominated convergence of difference quotients. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock
open scoped NNReal Pointwise

private def angularExp (k : ℕ) (t : ℝ) := Complex.exp (t*Complex.I)^k

private theorem angularExp_shift (k : ℕ) {P : ℝ → ℝ}
    (hp : Function.Periodic P (2*π)) (h : ℝ) :
    (∫ t in -π..π, angularExp k t * P (t+h)) =
      angularExp k (-h) * ∫ t in -π..π, angularExp k t * P t := by
  let F := fun t : ℝ => angularExp k t * (P t : ℂ)
  have hF : Function.Periodic F (2*π) := by
    intro x
    simp only [F,angularExp,hp x,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  have hi := hF.intervalIntegral_add_eq (-π+h) (-π)
  rw [show -π+h+2*π = π+h by ring, show -π+2*π = π by ring,
    ← intervalIntegral.integral_comp_add_right] at hi
  change _ = _ * ∫ t in -π..π, F t
  rw [← hi,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [F,angularExp]
  rw [← mul_assoc,← mul_pow,← Complex.exp_add,
    show (↑(-h) : ℂ)*Complex.I + ↑(t+h)*Complex.I = t*Complex.I by push_cast; ring]

private theorem angularExp_parts (k : ℕ) {P Q : ℝ → ℝ} (hp : Function.Periodic P (2*π))
    (hc : Continuous P) (hd : ∀ᵐ t, HasDerivAt P (Q t) t) {L : ℝ}
    (hb : ∀ x y, ‖P x-P y‖ ≤ L*‖x-y‖) :
    (∫ t in -π..π, angularExp k t * Q t) =
      (-(k:ℂ)*Complex.I) * ∫ t in -π..π, angularExp k t * P t := by
  let F := fun h t : ℝ => angularExp k t * (P (t+h) : ℂ)
  let Z := fun h : ℝ => ∫ t in -π..π, F h t
  have hZ : Z = fun h => angularExp k (-h) * ∫ t in -π..π, angularExp k t * P t :=
    funext (angularExp_shift k hp)
  have he : HasDerivAt (fun h : ℝ => angularExp k (-h)) (-(k:ℂ)*Complex.I) 0 := by
    have ha := ((((hasDerivAt_id' (0:ℝ)).neg.ofReal_comp).mul_const Complex.I).const_mul
      (k:ℂ)).cexp
    simp only [Complex.exp_natCast_mul] at ha
    simpa [angularExp] using ha
  have hl : HasDerivAt Z ((-(k:ℂ)*Complex.I) * ∫ t in -π..π, angularExp k t * P t) 0 := by
    rw [hZ]
    exact he.mul_const _
  apply HasDerivAt.unique _ hl
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let D := fun h t : ℝ => h⁻¹ • (F h t - F 0 t)
  have hFc (h : ℝ) : Continuous (F h) := by unfold F angularExp; fun_prop
  have hs (h : ℝ) : h⁻¹ • (Z (0+h) - Z 0) = ∫ t in -π..π, D h t := by
    unfold Z D
    rw [zero_add,intervalIntegral.integral_smul,intervalIntegral.integral_sub
      ((hFc _).intervalIntegrable _ _) ((hFc _).intervalIntegrable _ _)]
  simp_rw [hs,intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => L) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall (fun h =>
      (show Continuous (D h) by unfold D; fun_prop).aestronglyMeasurable)
  · filter_upwards [self_mem_nhdsWithin] with h hh
    have hh' : h ≠ 0 := hh
    filter_upwards with t
    simp only [D,F,add_zero,← mul_sub,← Complex.ofReal_sub,norm_smul,norm_inv,
      norm_mul,angularExp,norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow,one_mul,
      Complex.norm_real]
    rw [inv_mul_le_iff₀ (norm_pos_iff.mpr hh'),mul_comm ‖h‖]
    simpa only [add_sub_cancel_left] using hb (t+h) t
  · filter_upwards [ae_restrict_of_ae hd] with t ht
    have hu := ((ht.ofReal_comp).const_mul (angularExp k t))
    have hv := hasDerivAt_iff_tendsto_slope_zero.mp hu
    simpa only [D,F,add_zero] using hv

/-- The radial Jordan parametrization used by the common moment estimate. -/
def radialMomentCurve (s : ℝ → ℝ) (t : ℝ) : ℂ :=
  Complex.exp (t*Complex.I) * ↑(√(s t) * exp (1-s t))

/-- The angle integral of ξ^k dfρ divided by 2πi. -/
def angularMoment (k : ℕ) (ρ : ℝ) (s : ℝ → ℝ) : ℂ :=
  (2*π*Complex.I)⁻¹ * ∫ t in -π..π,
    radialMomentCurve s t ^ k * ↑(exp (-ρ*s t) * deriv s t)

theorem angularMoment_eq_primitive {s : ℝ → ℝ} {L : ℝ≥0} (hs : LipschitzWith L s)
    (hp : Function.Periodic s (2*π)) (hd : ∀ᵐ t, DifferentiableAt ℝ s t)
    {U : ℝ} (hb : ∀ t, s t ∈ Icc 0 U) (k : ℕ) (ρ : ℝ) :
    angularMoment k ρ s = primitiveMoment k (k+ρ) s := by
  let w := radialMomentWeight k (k+ρ)
  let P := radialMomentPrimitive k (k+ρ)
  have hw : Continuous w := by unfold w radialMomentWeight; fun_prop
  have hP (u : ℝ) : HasDerivAt P (w u) u :=
    intervalIntegral.integral_hasDerivAt_right (hw.intervalIntegrable _ _)
      (hw.stronglyMeasurableAtFilter _ _) hw.continuousAt
  have hc : Continuous P := continuous_iff_continuousAt.mpr (fun u => (hP u).continuousAt)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := (0:ℝ)) (b := U)).exists_bound_of_continuousOn
    hw.continuousOn
  have hB0 := (norm_nonneg _).trans (hB _ (hb 0))
  have hps : ∀ x y : ℝ, ‖(P ∘ s) x - (P ∘ s) y‖ ≤ B*L * ‖x-y‖ := by
    intro x y
    change ‖(∫ v in 0..s x, w v) - (∫ v in 0..s y, w v)‖ ≤ _
    rw [intervalIntegral.integral_interval_sub_left (hw.intervalIntegrable _ _)
      (hw.intervalIntegrable _ _)]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := B) (fun u hu => hB u (uIcc_subset_Icc (hb y) (hb x) (uIoc_subset_uIcc hu)))).trans ?_
    rw [← Real.norm_eq_abs,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs.norm_sub_le x y) hB0
  have he := angularExp_parts k (hp.comp P) (hc.comp hs.continuous)
    (Q := fun t => w (s t) * deriv s t)
    (hd.mono (fun t ht => (hP _).comp t ht.hasDerivAt)) hps
  have hq (t : ℝ) : radialMomentCurve s t ^ k * ↑(exp (-ρ*s t) * deriv s t) =
      angularExp k t * ↑(w (s t) * deriv s t) := by
    have hf : exp ((k:ℝ) - (k+ρ)*s t) = exp (1-s t)^k * exp (-ρ*s t) := by
      rw [← Real.exp_natCast_mul,← Real.exp_add]
      congr 1
      ring
    unfold radialMomentCurve angularExp w radialMomentWeight
    rw [hf]
    simp only [mul_pow,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  unfold angularMoment
  simp_rw [hq]
  rw [he]
  change _ = -(k : ℂ) / (2*π) * ∫ t in -π..π, angularExp k t * P (s t)
  have hp' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  dsimp only [Function.comp_apply]
  field_simp

variable {K : Set ℂ} {r : ℝ → ℝ} {κ ρ l C : ℝ} {k : ℕ}

theorem HasRadialMask.periodic (hr : HasRadialMask K r) :
    Function.Periodic r (2*π) := by
  intro t
  have he (x : ℝ) (hx : 0 < x) : x ≤ r (t+2*π) ↔ x ≤ r t := by
    rw [← hr.2 _ _ hx,← hr.2 _ _ hx]
    simp only [circleMap_zero,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_ofNat,
      add_mul,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]
  apply le_antisymm
  · by_cases ht : 0 < r (t+2*π)
    · exact (he _ ht).mp le_rfl
    exact le_trans (le_of_not_gt ht) (hr.1 t)
  · by_cases ht : 0 < r t
    · exact (he _ ht).mpr le_rfl
    exact le_trans (le_of_not_gt ht) (hr.1 _)

/-- Explicit decay of the parametrized differential moments. The a.e. derivative
hypothesis is stated separately from the Lipschitz bound. -/
theorem HasRadialMask.angular_moment_decay (hr : HasRadialMask K r) (hK : IsCompact K)
    (hc : Continuous r) (hκ : 0 < κ) (hρ : |ρ| ≤ 1/2) (hl : 0 ≤ l)
    (hs : ∀ t, l ≤ κ * r t^2) (hk : k ≠ 0) (hC : 0 ≤ C)
    (hE : localizationExcess (h := 1) zero_lt_one (hK.smul (√(κ*(k+ρ)))) ≤ C*exp (-l*k))
    {L : ℝ≥0} (hL : LipschitzWith L (fun t => κ*r t^2))
    (hd : ∀ᵐ t, DifferentiableAt ℝ (fun u => κ*r u^2) t) :
    ‖angularMoment k ρ (fun t => κ*r t^2)‖ ≤
      √((exp (l/2)+C)*(1+C+√(κ*volume.real K/π))*exp 4) *
        √k * exp (-(critical-(1-l)/2)*k) := by
  obtain ⟨B,hB⟩ := hK.isBounded.exists_norm_le
  have hb (t : ℝ) : κ*r t^2 ∈ Icc 0 (κ*B^2) := by
    refine ⟨hl.trans (hs t),mul_le_mul_of_nonneg_left ?_ hκ.le⟩
    rcases (hr.1 t).eq_or_lt with h | h
    · rw [← h]
      simpa using sq_nonneg B
    have hh := hB _ ((hr.2 t (r t) h).mpr le_rfl)
    rw [norm_circleMap_zero,abs_of_pos h] at hh
    exact pow_le_pow_left₀ h.le hh _
  rw [angularMoment_eq_primitive hL (hr.periodic.comp (fun x => κ*x^2)) hd hb]
  exact hr.primitive_moment_decay hK hc hκ hρ hl hs hk hC hE

#print axioms angularMoment_eq_primitive
#print axioms HasRadialMask.angular_moment_decay
end Wigner.Oval
