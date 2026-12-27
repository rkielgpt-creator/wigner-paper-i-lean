module
public import StripShearRadius

@[expose] public section

/-!
# The all-scale upper gap for small quadratic shears

Account 5 for Ryan Kielhorn. The sheared disk of the planar team's
strip.tex, Corollary bp:shear, in the original physical coordinates.
Use the Lean team's positive_strip and the actual localization of
Account 5. The gap is uniform over the small shear interval at each h.
-/
noncomputable section
namespace Wigner.Strip.Shear
open Set Real MeasureTheory Wigner.Fock Wigner.Strip.Chord Wigner.Strip.Interior

/-- The real spectral edge is strictly below one for every positive h.
The operator is the one pairing against the physical Wigner integral on
the closed mask q² + (p - δq²)² ≤ 1. -/
theorem shear_spectral_gap :
    ∃ η : ℝ, 0 < η ∧ ∃ d : ℝ → ℝ,
      (∀ h, 0 < h → 0 < d h) ∧
      (∃ R c : ℝ, 1 < R ∧ 0 < c ∧ ∀ h, d h = 1/4 * (c * min h 1 * exp (-R^2/h))) ∧
      ∀ δ : ℝ, |δ| < η →
        StrictConvex ℝ (shearMask δ) ∧ (0 : ℂ) ∈ interior (shearMask δ) ∧
        (δ ≠ 0 → ∀ F : (ℝ × ℝ) →ᵃ[ℝ] (ℝ × ℝ),
          Wigner.Shear.oval δ ≠ F '' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ 1}) ∧
        ∃ hk : IsCompact (shearMask δ), ∀ {h : ℝ} (hh : 0 < h),
          (∀ f g : WaveSpace, inner ℂ g (localization hh hk f) =
            ∫ z in {z : ℂ | z.re ^ 2 + (z.im - δ * z.re ^ 2) ^ 2 ≤ 1}, wignerLp h f g z) ∧
          IsSelfAdjoint (localization hh hk) ∧
          spectrum ℂ (localization hh hk) =
            (algebraMap ℝ ℂ) '' spectrum ℝ (localization hh hk) ∧
          (spectrum ℝ (localization hh hk)).Nonempty ∧
          sSup (spectrum ℝ (localization hh hk)) ≤ 1 - d h := by
  have hs : log 2 / 2 < 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  obtain ⟨ε, hε, d, hd, hform, hstrip⟩ := positive_strip hs
  obtain ⟨η, hη, hshear⟩ := shear_radius zero_lt_one hε
  refine ⟨η, hη, d, hd, hform, ?_⟩
  intro δ hδ
  obtain ⟨f, hp, hf, hr, he, hK⟩ := hshear δ hδ
  obtain ⟨_, _, _, hc, _, h₀, hk, hspec⟩ :=
    hstrip f (fun z _ => hp z) hf (fun t => (hr t).1) he
  rw [← hK]
  refine ⟨hc, h₀, fun hn => Wigner.Shear.not_affine_disk hn, hk, ?_⟩
  intro h hh
  refine ⟨?_, hspec hh⟩
  intro u v
  rw [localization_inner, hK]
  rfl

#print axioms shear_spectral_gap
end Wigner.Strip.Shear
