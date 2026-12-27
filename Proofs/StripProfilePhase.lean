module
public import GenericStripPhysical

@[expose] public section

/-! Section 8. Separate the frequency of the perturbation from the Hermite
index by selecting one of two phases. The Fourier sign is positive. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set MeasureTheory

def coeff (j : ℕ) (F : ℝ → ℂ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ t in -π..π, Complex.exp (t * Complex.I) ^ j * F t

def modulate (n : ℕ) (β : ℝ) (F : ℝ → ℂ) (t : ℝ) : ℂ :=
  F t * (cos (n * t + β) : ℂ)

theorem modulate_continuous (n : ℕ) (β : ℝ) {F : ℝ → ℂ} (hF : Continuous F) :
    Continuous (modulate n β F) := by
  unfold modulate
  fun_prop

/-- A pointwise rotation recovers the difference frequency. -/
private theorem phase_rotation (j n : ℕ) (F : ℝ → ℂ) (t : ℝ) :
    Complex.exp (t * Complex.I)^j * F t =
      Complex.exp (t * Complex.I)^(j+n) * modulate n 0 F t +
      Complex.I * (Complex.exp (t * Complex.I)^(j+n) * modulate n (π/2) F t) := by
  have h : (↑(cos ((n:ℝ) * t)) : ℂ) + Complex.I * ↑(cos ((n:ℝ)*t + π/2)) =
      (Complex.exp (t*Complex.I)^n)⁻¹ := by
    rw [← Complex.exp_natCast_mul, ← mul_assoc,
      show (n:ℂ)*(t:ℂ) = (((n:ℝ)*t:ℝ):ℂ) by push_cast; rfl,
      ← Complex.exp_neg,← neg_mul,Complex.exp_mul_I,
      Complex.cos_neg,Complex.sin_neg,← Complex.ofReal_cos,← Complex.ofReal_sin,
      cos_add_pi_div_two,Complex.ofReal_neg]
    ring
  have hn := pow_ne_zero n (Complex.exp_ne_zero (t*Complex.I))
  unfold modulate
  rw [add_zero,pow_add]
  calc
    _ = Complex.exp (t * Complex.I)^j * F t *
        (Complex.exp (t*Complex.I)^n * (Complex.exp (t*Complex.I)^n)⁻¹) := by
      rw [mul_inv_cancel₀ hn,mul_one]
    _ = _ := by rw [← h]; ring

theorem phase_identity (j n : ℕ) {F : ℝ → ℂ} (hF : Continuous F) :
    coeff j F = coeff (j+n) (modulate n 0 F) +
      Complex.I * coeff (j+n) (modulate n (π/2) F) := by
  let g := fun (β t : ℝ) => Complex.exp (t*Complex.I)^(j+n) * modulate n β F t
  have hg (β) : Continuous (g β) := by
    unfold g
    exact Continuous.mul (by fun_prop) (modulate_continuous n β hF)
  have he : (∫ t in -π..π, Complex.exp (t * Complex.I)^j * F t) =
      (∫ t in -π..π, g 0 t) + Complex.I * ∫ t in -π..π, g (π/2) t := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add ((hg 0).intervalIntegrable _ _)
        ((show Continuous (fun t => Complex.I * g (π/2) t) by exact continuous_const.mul (hg (π/2))).intervalIntegrable _ _)]
    exact intervalIntegral.integral_congr fun t _ => phase_rotation j n F t
  unfold coeff
  rw [he]
  dsimp only [g]
  ring

/-- A phase works even if the other Fourier coefficient nearly cancels the first. -/
theorem choose_phase {j k : ℕ} (hjk : j ≤ k) {F : ℝ → ℂ} (hF : Continuous F) :
    ∃ β : ℝ, (β = 0 ∨ β = π/2) ∧
      ‖coeff j F‖ / 2 ≤ ‖coeff k (modulate (k-j) β F)‖ := by
  have he := phase_identity j (k-j) hF
  rw [Nat.add_sub_of_le hjk] at he
  have ht := norm_add_le (coeff k (modulate (k-j) 0 F))
    (Complex.I * coeff k (modulate (k-j) (π/2) F))
  rw [← he,norm_mul,Complex.norm_I,one_mul] at ht
  by_cases h : ‖coeff j F‖ / 2 ≤ ‖coeff k (modulate (k-j) 0 F)‖
  · exact ⟨0,Or.inl rfl,h⟩
  · exact ⟨π/2,Or.inr rfl,by linarith⟩

theorem coeff_sub (k : ℕ) {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    coeff k (fun t => F t - G t) = coeff k F - coeff k G := by
  have hf : Continuous (fun t : ℝ => Complex.exp (t*Complex.I)^k * F t) := by fun_prop
  have hg : Continuous (fun t : ℝ => Complex.exp (t*Complex.I)^k * G t) := by fun_prop
  simp only [coeff,mul_sub,intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]

theorem coeff_const_mul (k : ℕ) (F : ℝ → ℂ) (a : ℂ) :
    coeff k (fun t => a * F t) = a * coeff k F := by
  unfold coeff
  simp_rw [show ∀ t : ℝ, Complex.exp (t*Complex.I)^k * (a * F t) =
    a * (Complex.exp (t*Complex.I)^k * F t) by intro; ring]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem coeff_bound (k : ℕ) {F : ℝ → ℂ} {ε : ℝ} (he : ∀ t, ‖F t‖ ≤ ε) :
    ‖coeff k F‖ ≤ ε := by
  rw [coeff,norm_mul,norm_inv,norm_mul,Complex.norm_ofNat,
    Complex.norm_of_nonneg pi_pos.le]
  have hb : ∀ t ∈ uIoc (-π) π, ‖Complex.exp (t*Complex.I)^k * F t‖ ≤ ε := by
    intro t _
    rw [norm_mul,norm_pow,Complex.norm_exp_ofReal_mul_I,one_pow,one_mul]
    exact he t
  apply (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun t : ℝ => Complex.exp (t*Complex.I)^k * F t) hb) (by positivity)).trans
  rw [abs_of_pos (by linarith [pi_pos] : 0 < π - -π)]
  exact le_of_eq (by field_simp; ring)

/-- The error may be uniform in the angle rather than an estimate on a Fourier mode. -/
theorem coeff_lower_of_error {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G)
    (k : ℕ) {a ε : ℝ} (ha : 0 ≤ a) (he : ∀ t, ‖G t - (a:ℂ) * F t‖ ≤ ε) :
    a * ‖coeff k F‖ - ε ≤ ‖coeff k G‖ := by
  have h := coeff_bound k he
  have hm : Continuous (fun t => (a:ℂ)*F t) := continuous_const.mul hF
  rw [coeff_sub k hG hm,coeff_const_mul] at h
  have ht := norm_sub_norm_le (↑a * coeff k F) (coeff k G)
  rw [norm_sub_rev,norm_mul,Complex.norm_of_nonneg ha] at ht
  linarith

#print axioms choose_phase
#print axioms coeff_lower_of_error
end Wigner.Oval.StripProfile

end


/-! Section 8. A two-mode test for a prescribed positive excess. The two
radial masks are compared before taking real parts, so the perturbation
frequency and Hermite index can differ. -/
noncomputable section
namespace Wigner.Oval.StripProfile
open Real Set MeasureTheory Wigner.Fock Wigner.Strip.Generic Wigner.Strip.Interior

structure TestMask where
  K : Set ℂ
  r : ℝ → ℝ
  compact : IsCompact K
  radial : HasRadialMask K r
  continuous : Continuous r

namespace TestMask

def entry (P : TestMask) (k : ℕ) : ℂ :=
  ∫ z in P.K, cross 1 z 0 k

def error (P : TestMask) : ℝ :=
  localizationExcess (h := 1) zero_lt_one P.compact

def budget (P : TestMask) (E : ℝ) : ℝ :=
  (1 + E - (P.entry 0).re) * (1 + E + √(volume.real P.K / (2*π)))

theorem entry_sq_le (P : TestMask) {k : ℕ} (hk : k ≠ 0)
    {E : ℝ} (he : P.error ≤ E) : ‖P.entry k‖^2 ≤ P.budget E :=
  vacuum_compression P.compact he hk

def prefactor (k : ℕ) : ℝ := √2 ^ k / √(k.factorial : ℝ)

def partialGamma (P : TestMask) (k : ℕ) (t : ℝ) : ℂ :=
  ↑(gammaTail k 0 - gammaTail k ((P.r t)^2))

theorem continuous_partialGamma (P : TestMask) (k : ℕ) : Continuous (P.partialGamma k) :=
  Complex.continuous_ofReal.comp (continuous_const.sub
    (gammaTail_continuous_comp k (P.continuous.pow 2) (fun _ => sq_nonneg _)))

private theorem primitive_as_gamma (k : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    radialMomentPrimitive k 1 s = exp k * (gammaTail k 0 - gammaTail k s) := by
  rw [gammaTail, gammaTail, intervalIntegral.integral_Ioi_sub_Ioi (gammaDensity_integrable k) hs,
    radialMomentPrimitive, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : 0 ≤ u := (show u ∈ Icc (0 : ℝ) s by rwa [← uIcc_of_le hs]).1
  dsimp only
  unfold radialMomentWeight gammaDensity
  rw [one_mul, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hu',
    show (1/2:ℝ)*k = k/2 by ring, exp_sub, Real.exp_neg]
  ring

theorem entry_as_coeff (P : TestMask) {k : ℕ} (hk : k ≠ 0) :
    P.entry k = (prefactor k : ℂ) * coeff k (P.partialGamma k) := by
  have hbase := P.radial.vacuum_moment (k := k) (d := 1) (s := fun t => (P.r t)^2)
    P.compact zero_lt_one (by simp) hk
  have h (t : ℝ) : Complex.exp (t*Complex.I)^k *
        (radialMomentPrimitive k 1 ((P.r t)^2) : ℂ) =
      (exp k : ℂ) * (Complex.exp (t*Complex.I)^k * P.partialGamma k t) := by
    rw [primitive_as_gamma k (sq_nonneg _),Complex.ofReal_mul,partialGamma]
    ring
  rw [entry,hbase,primitiveMoment]
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul,coeff,vacuumMomentFactor,prefactor,
    sqrt_one,mul_one,mul_one,Real.exp_neg]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  have he' : (exp k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
  have hf' : (↑(√(k.factorial:ℝ)):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hp' : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
  push_cast
  field_simp
  simp only [mul_comm]

def gammaDifference (P Q : TestMask) (k : ℕ) (t : ℝ) : ℂ :=
  ↑(gammaTail k ((Q.r t)^2) - gammaTail k ((P.r t)^2))

theorem difference_eq (P Q : TestMask) (k : ℕ) :
    P.gammaDifference Q k = fun t => P.partialGamma k t - Q.partialGamma k t := by
  funext t
  simp only [gammaDifference,partialGamma,Complex.ofReal_sub]
  ring

theorem entry_difference (P Q : TestMask) {k : ℕ} (hk : k ≠ 0) :
    P.entry k - Q.entry k = (prefactor k : ℂ) * coeff k (P.gammaDifference Q k) := by
  rw [P.entry_as_coeff hk,Q.entry_as_coeff hk,difference_eq,coeff_sub k
    (P.continuous_partialGamma k) (Q.continuous_partialGamma k),mul_sub]

/-- One of the two signs beats its own shifted determinant threshold. -/
theorem signed_test (P Q : TestMask) {k : ℕ} (hk : k ≠ 0)
    {E H : ℝ} {F : ℝ → ℂ} (hF : Continuous F) {a ε B : ℝ} (ha : 0 ≤ a)
    (he : ∀ t, ‖P.gammaDifference Q k t - (a:ℂ)*F t‖ ≤ ε)
    (hp : P.budget E ≤ B^2) (hq : Q.budget H ≤ B^2) (hb : 0 ≤ B)
    (hgap : 2*B < prefactor k * (a*‖coeff k F‖ - ε)) :
    E < P.error ∨ H < Q.error := by
  by_contra! h
  have h₁ : ‖P.entry k‖ ≤ B := by
    nlinarith only [(P.entry_sq_le hk h.1).trans hp, norm_nonneg (P.entry k),hb]
  have h₂ : ‖Q.entry k‖ ≤ B := by
    nlinarith only [(Q.entry_sq_le hk h.2).trans hq, norm_nonneg (Q.entry k),hb]
  have hG : Continuous (P.gammaDifference Q k) := by
    rw [difference_eq]
    exact (P.continuous_partialGamma k).sub (Q.continuous_partialGamma k)
  have hpref : 0 ≤ prefactor k := by unfold prefactor; positivity
  apply hgap.not_ge
  calc
    _ ≤ prefactor k * ‖coeff k (P.gammaDifference Q k)‖ :=
      mul_le_mul_of_nonneg_left (coeff_lower_of_error hF hG k ha he) hpref
    _ = ‖P.entry k - Q.entry k‖ := by
      rw [entry_difference P Q hk,norm_mul,Complex.norm_of_nonneg hpref]
    _ ≤ ‖P.entry k‖ + ‖Q.entry k‖ := norm_sub_le _ _
    _ ≤ _ := by linarith

/-- For each of the two possible phases, the argument supplies a pair of
masks, one per sign. The two excess targets may depend on the actual masks. -/
theorem two_frequency_test (P Q : ℝ → TestMask) {j k : ℕ} (hk : k ≠ 0) (hjk : j ≤ k)
    {F : ℝ → ℂ} (hF : Continuous F) {a ε B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ B)
    (E H : ℝ → ℝ)
    (he : ∀ β : ℝ, β = 0 ∨ β = π/2 → ∀ t,
      ‖(P β).gammaDifference (Q β) k t - (a:ℂ) * modulate (k-j) β F t‖ ≤ ε)
    (hp : ∀ β : ℝ, β = 0 ∨ β = π/2 → (P β).budget (E β) ≤ B^2)
    (hq : ∀ β : ℝ, β = 0 ∨ β = π/2 → (Q β).budget (H β) ≤ B^2)
    (hgap : 2*B < prefactor k * (a*(‖coeff j F‖/2) - ε)) :
    ∃ β : ℝ, (β = 0 ∨ β = π/2) ∧ (E β < (P β).error ∨ H β < (Q β).error) := by
  obtain ⟨β,hβ,hc⟩ := choose_phase hjk hF
  refine ⟨β,hβ,signed_test (P β) (Q β) hk (modulate_continuous (k-j) β hF)
    ha (he β hβ) (hp β hβ) (hq β hβ) hb ?_⟩
  exact hgap.trans_le (mul_le_mul_of_nonneg_left
    (sub_le_sub_right (mul_le_mul_of_nonneg_left hc ha) ε) (by unfold prefactor; positivity))

#print axioms entry_difference
#print axioms two_frequency_test
end TestMask
end Wigner.Oval.StripProfile
