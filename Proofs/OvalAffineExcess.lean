module
public import OvalAffineCovariance
public import OvalExcessConverse

@[expose] public section

/-! Transport of the physical spectral excess to an affine chart at each dilation. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter MeasureTheory Wigner.Fock
open scoped Pointwise

theorem phaseSqueeze_inv {s : ℝ} (hs : s ≠ 0) (z : ℂ) :
    phaseSqueeze s⁻¹ (phaseSqueeze s z) = z := by
  apply Complex.ext <;> simp [phaseSqueeze, hs]

theorem phaseSqueeze_continuous (s : ℝ) : Continuous (phaseSqueeze s) := by
  have he (z : ℂ) : phaseSqueeze s z =
      ((s*z.re:ℝ) : ℂ) + ((s⁻¹*z.im:ℝ) : ℂ)*Complex.I := by
    apply Complex.ext <;> simp [phaseSqueeze]
  rw [show phaseSqueeze s = _ from funext he]
  fun_prop

def affinePhaseHomeomorph {s : ℝ} (hs : 0 < s) (w : ℂ) (t : ℝ) : ℂ ≃ₜ ℂ := by
  let F := fun z : ℂ => phaseSqueeze s⁻¹ ((planeRotation t).symm (z-w))
  have hl (z : ℂ) : F (affinePhase w t s z) = z := by
    simp [F, affinePhase, add_sub_cancel_left, phaseSqueeze_inv hs.ne']
  have hr (z : ℂ) : affinePhase w t s (F z) = z := by
    have hInv := phaseSqueeze_inv (inv_ne_zero hs.ne') ((planeRotation t).symm (z-w))
    rw [inv_inv] at hInv
    change w + (planeRotation t) (phaseSqueeze s (phaseSqueeze s⁻¹
      ((planeRotation t).symm (z-w)))) = z
    rw [hInv, LinearIsometryEquiv.apply_symm_apply]
    abel
  refine ⟨⟨affinePhase w t s,F,hl,hr⟩,?_,?_⟩
  · unfold affinePhase
    exact continuous_const.add ((planeRotation t).continuous.comp (phaseSqueeze_continuous s))
  · exact (phaseSqueeze_continuous s⁻¹).comp (by fun_prop)

theorem affinePhase_preimage_compact {K : Set ℂ} (hK : IsCompact K)
    {s : ℝ} (hs : 0 < s) (w : ℂ) (t : ℝ) :
    IsCompact (affinePhase w t s ⁻¹' K) := by
  let A := affinePhaseHomeomorph hs w t
  change IsCompact (A ⁻¹' K)
  exact A.isCompact_preimage.2 hK

private theorem affinePhase_scale {s R t : ℝ} (w z : ℂ) :
    affinePhase (R • w) t s (R • z) = R • affinePhase w t s z := by
  have hS : phaseSqueeze s (R • z) = R • phaseSqueeze s z := by
    apply Complex.ext <;> simp [phaseSqueeze] <;> ring
  unfold affinePhase
  rw [hS, map_smul, smul_add]

private theorem scale_affine_preimage {K : Set ℂ} {s R t : ℝ}
    (hR : R ≠ 0) (w : ℂ) :
    R • (affinePhase w t s ⁻¹' K) =
      affinePhase (R • w) t s ⁻¹' (R • K) := by
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨affinePhase w t s x,hx,(affinePhase_scale w x).symm⟩
  · rintro ⟨y,hy,he⟩
    let x := R⁻¹ • z
    have hx : R • x = z := smul_inv_smul₀ hR z
    refine ⟨x,?_,hx⟩
    change affinePhase w t s x ∈ K
    have hy' : R • y = R • affinePhase w t s x := by
      rw [← affinePhase_scale, hx]
      exact he
    exact (smul_right_injective ℂ hR hy') ▸ hy

/-- Upper excess can only decrease on pulling a compact mask back through the chart.
    The chart's translation in the physical integral is scaled by R. -/
theorem localizationExcess_affine_preimage_le {K : Set ℂ} (hK : IsCompact K)
    {R t s : ℝ} (hR : 0 < R) (hs : 0 < s) (w : ℂ) :
    localizationExcess (h := 1) zero_lt_one ((affinePhase_preimage_compact hK hs w t).smul R) ≤
      localizationExcess (h := 1) zero_lt_one (hK.smul R) := by
  let hH := affinePhase_preimage_compact hK hs w t
  have h := (localizationExcess_le_iff zero_lt_one (hK.smul R)).1 le_rfl
  refine (localizationExcess_le_iff zero_lt_one (hH.smul R)).2 ⟨h.1,fun f => ?_⟩
  rw [scale_affine_preimage hR.ne', ← affineWave_integral hs]
  simpa only [affineWave_norm] using h.2 (affineWave hs (R • w) t f)

/-- The normalized k-progression inherits eventual exponential decay from the
    original n-progression, with n = p*k. -/
theorem localizationExcess_affine_subsequence {K : Set ℂ} (hK : IsCompact K)
    {t s : ℝ} (hs : 0 < s) (w : ℂ) {b c l C : ℝ} {p : ℕ} (hp : 0 < p)
    (hb : |b| ≤ (p:ℝ)/2) (hl : l ≤ c*(p:ℝ)) (hC : 0 ≤ C)
    (hE : ∀ᶠ n : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      (hK.smul (√((n:ℝ)+b))) ≤ C*exp (-c*(n:ℝ))) :
    ∀ᶠ k : ℕ in atTop, localizationExcess (h := 1) zero_lt_one
      ((affinePhase_preimage_compact hK hs w t).smul
        (√((p:ℝ)*((k:ℝ)+b/(p:ℝ))))) ≤ C*exp (-l*(k:ℝ)) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hE
  refine eventually_atTop.2 ⟨max N 1,fun k hk => ?_⟩
  have hkp : k ≤ p*k := by
    calc
      k = 1*k := (one_mul k).symm
      _ ≤ p*k := Nat.mul_le_mul_right k hp
  have hBound := hN (p*k) ((le_max_left _ _).trans (hk.trans hkp))
  have hp' : (0:ℝ) < p := by exact_mod_cast hp
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast (le_max_right N 1).trans hk
  have hi : 0 < ((p*k:ℕ):ℝ)+b := by
    push_cast
    nlinarith [(abs_le.mp hb).1, mul_nonneg hp'.le (show 0 ≤ (k:ℝ)-1 by linarith)]
  have hsqrt : (p:ℝ)*((k:ℝ)+b/(p:ℝ)) = ((p*k:ℕ):ℝ)+b := by
    push_cast
    field_simp [hp'.ne']
  rw [hsqrt]
  refine ((localizationExcess_affine_preimage_le hK (Real.sqrt_pos.2 hi) hs w).trans hBound).trans ?_
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right hl (Nat.cast_nonneg (α := ℝ) k)]

#print axioms affinePhase_preimage_compact
#print axioms localizationExcess_affine_preimage_le
#print axioms localizationExcess_affine_subsequence
end Wigner.Oval
