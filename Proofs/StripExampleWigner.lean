module
public import StripShearDilation
public import StripFourthHarmonic
public import OvalExcessConverse

@[expose] public section

/-!
# The two examples in bp:shear on actual physical waves

Account 5 for Ryan Kielhorn. Use the spectral form comparison of
OvalExcessConverse and the exact unitary change of scale. The same
positive gap function works for both masks, independently of the wave.
-/
noncomputable section
namespace Wigner.Strip
open Set Real MeasureTheory Wigner.Fock Wigner.Strip.Interior Wigner.Oval
open scoped Pointwise

private theorem example_transfer {K : Set ℂ} (hk : IsCompact K)
    {d : ℝ → ℝ} (hbound : ∀ {h : ℝ} (hh : 0 < h),
      sSup (spectrum ℝ (localization hh hk)) ≤ 1 - d h) :
    (∀ h : ℝ, 0 < h → ∀ f : WaveSpace,
      (∫ z in K, wignerLp h f f z).re ≤ (1 - d h) * ‖f‖^2) ∧
    ∀ T : ℝ, 0 < T → ∀ f : WaveSpace,
      (∫ z in T • K, wignerLp 1 f f z).re ≤ (1 - d ((T^2)⁻¹)) * ‖f‖^2 := by
  have hb (h : ℝ) (hh : 0 < h) (f : WaveSpace) :
      (∫ z in K, wignerLp h f f z).re ≤ (1 - d h) * ‖f‖^2 := by
    rw [← localization_inner hh hk]
    exact (wave_form_le_spectral_edge (Wigner.Oval.localization_selfAdjoint hh hk) f).trans
      (mul_le_mul_of_nonneg_right (hbound hh) (sq_nonneg _))
  refine ⟨hb, ?_⟩
  intro T hT f
  rw [← localization_inner (h := 1) zero_lt_one (hk.smul T),
    ← localization_dilation_inner hT hk, localization_inner]
  simpa only [LinearIsometryEquiv.norm_map] using
    hb ((T^2)⁻¹) (by positivity) (waveDilation hT f)

private theorem gap_mono {R S c e h : ℝ} (hR : 0 < R) (hRS : R ≤ S)
    (hc : 0 < c) (hce : c ≤ e) (hh : 0 < h) :
    1/4 * (c * min h 1 * exp (-S^2/h)) ≤
      1/4 * (e * min h 1 * exp (-R^2/h)) := by
  have hr := div_le_div_of_nonneg_right (neg_le_neg (pow_le_pow_left₀ hR.le hRS 2)) hh.le
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (mul_le_mul_of_nonneg_right hce (by positivity)) (exp_le_exp.mpr hr)
    (exp_pos _).le (mul_nonneg (hc.le.trans hce) (by positivity))) (by norm_num)

/-- Simultaneous physical Wigner gaps on both examples. The amplitude
threshold and the whole function d are fixed before the body and scale. -/
theorem strip_examples_wigner :
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ → ℝ,
      (∀ h, 0 < h → 0 < d h) ∧
      (∃ R c : ℝ, 1 < R ∧ 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
      ∀ δ : ℝ, |δ| < η → ∀ K : Set ℂ,
        (K = Shear.shearMask δ ∨ K = Chord.radialBody (Fourth.radius δ)) →
        (∀ h : ℝ, 0 < h → ∀ f : WaveSpace,
          (∫ z in K, wignerLp h f f z).re ≤ (1 - d h) * ‖f‖^2) ∧
        ∀ T : ℝ, 0 < T → ∀ f : WaveSpace,
          (∫ z in T • K, wignerLp 1 f f z).re ≤ (1 - d ((T^2)⁻¹)) * ‖f‖^2 := by
  obtain ⟨η, hη, d, _, ⟨R, c, hr, hc, hd⟩, hs⟩ := Shear.shear_dilation_gap
  obtain ⟨ε, hε, g, _, ⟨S, e, hw, he, hg⟩, hf⟩ := Fourth.fourth_harmonic_gap
  let D := fun h : ℝ => 1/4 * (min c e * min h 1 * exp (-(max R S)^2/h))
  refine ⟨min η ε, lt_min hη hε, D, fun h hh => by unfold D; positivity,
    ⟨max R S, min c e, hr.trans_le (le_max_left _ _), lt_min hc he, fun _ => rfl⟩, ?_⟩
  intro δ hδ K hK
  obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hδ
  rcases hK with rfl | rfl
  · obtain ⟨hk, hb, _⟩ := hs δ h₁
    apply example_transfer hk
    intro h hh
    apply (hb hh).trans
    apply sub_le_sub_left
    rw [hd]
    exact gap_mono (zero_lt_one.trans hr) (le_max_left _ _)
      (lt_min hc he) (min_le_left _ _) hh
  · obtain ⟨_, _, _, _, hk, hb⟩ := hf δ h₂
    apply example_transfer hk
    intro h hh
    apply (hb hh).2.2.2.trans
    apply sub_le_sub_left
    rw [hg]
    exact gap_mono (zero_lt_one.trans hw) (le_max_right _ _)
      (lt_min hc he) (min_le_right _ _) hh

#print axioms strip_examples_wigner
end Wigner.Strip
