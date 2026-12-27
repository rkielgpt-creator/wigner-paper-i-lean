module
public import StripShearSpectrum
public import OvalLocalizationDilation

@[expose] public section

/-!
# The strict spectral gap on all dilations of the sheared disk

Account 5 for Ryan Kielhorn. Transfer the exact same uniform gap by the
unitary dilation of OvalLocalizationDilation. The shear parameter acts
before the dilation of both coordinates.
-/
noncomputable section
namespace Wigner.Strip.Shear
open Set Real MeasureTheory Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise

theorem shear_dilation_gap :
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ → ℝ,
      (∀ h, 0 < h → 0 < d h) ∧
      (∃ R c : ℝ, 1 < R ∧ 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
      ∀ δ : ℝ, |δ| < η →
        ∃ hk : IsCompact (shearMask δ),
        (∀ {h : ℝ} (hh : 0 < h),
          sSup (spectrum ℝ (localization hh hk)) ≤ 1 - d h) ∧
        ∀ T : ℝ, 0 < T →
          (∀ f g : WaveSpace,
            inner ℂ g (localization (h := 1) zero_lt_one (hk.smul T) f) =
              ∫ z in T • shearMask δ, wignerLp 1 f g z) ∧
          IsSelfAdjoint (localization (h := 1) zero_lt_one (hk.smul T)) ∧
          (spectrum ℝ (localization (h := 1) zero_lt_one (hk.smul T))).Nonempty ∧
          sSup (spectrum ℝ (localization (h := 1) zero_lt_one (hk.smul T))) ≤
            1 - d ((T^2)⁻¹) ∧
          Wigner.Oval.localizationExcess (h := 1) zero_lt_one (hk.smul T) = 0 := by
  obtain ⟨η, hη, d, hd, hform, hshear⟩ := shear_spectral_gap
  refine ⟨η, hη, d, hd, hform, ?_⟩
  intro δ hδ
  obtain ⟨_, _, _, hk, hs⟩ := hshear δ hδ
  refine ⟨hk, fun hh => (hs hh).2.2.2.2, ?_⟩
  intro T hT
  have ht : 0 < (T^2)⁻¹ := by positivity
  have he := congrArg (fun S : Set ℂ => (algebraMap ℝ ℂ) ⁻¹' S)
    (Wigner.Oval.localization_dilation_spectrum hT hk)
  simp only [spectrum.preimage_algebraMap] at he
  refine ⟨localization_inner zero_lt_one (hk.smul T),
    Wigner.Oval.localization_selfAdjoint zero_lt_one (hk.smul T), ?_⟩
  rw [Wigner.Oval.localizationExcess, he]
  obtain ⟨_, _, _, hne, hgap⟩ := hs ht
  exact ⟨hne, hgap, max_eq_right (by linarith [hd _ ht])⟩

#print axioms shear_dilation_gap
end Wigner.Strip.Shear
