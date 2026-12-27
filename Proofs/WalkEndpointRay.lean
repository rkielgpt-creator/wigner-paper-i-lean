module
public import PhysicalEndpoint
public import WalkRates

@[expose] public section

/-!
# Spectral violation for the strip endpoint examples

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 161-164 at cfa6ea03. Account 5's PhysicalEndpoint supplies
the strict Wigner inequality on the two-mode trial state. We apply the
operator order argument of WalkRayleigh to this state at its original norm.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior Wigner.Strip.Endpoint MeasureTheory Filter Topology

private theorem spectrum_above_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : H →L[ℂ] H} (ha : IsSelfAdjoint A)
    {f : H} (hv : (inner ℂ f f).re < (inner ℂ f (A f)).re) :
    ∃ s ∈ spectrum ℝ A, 1 < s := by
  by_contra! hb
  have hle : A ≤ algebraMap ℝ (H →L[ℂ] H) 1 := (le_algebraMap_iff_spectrum_le ha).mpr hb
  rw [map_one] at hle
  have h := (ContinuousLinearMap.le_def.mp hle).re_inner_nonneg_right f
  change 0 ≤ (inner ℂ f (f - A f)).re at h
  rw [inner_sub_right, Complex.sub_re, sub_nonneg] at h
  exact hv.not_ge h

/-- The physical witness at Planck scale 1/k violates the unit-scale
spectral cap on the dilation by √k. -/
theorem endpoint_failure :
    ∀ᶠ k : ℕ in atTop, ∀ hc : IsCompact (shape k), ∃ s ∈ dilateSpectra hc, 1 < s := by
  filter_upwards [eventually_gt_atTop 0, violation] with k hk hv
  intro hc
  obtain ⟨f,hf,_,hlt⟩ := hv
  have ht : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have hh := inv_pos.mpr ht
  let g : WaveSpace := hf.toLp f
  have hg : ⇑g =ᵐ[volume] f := hf.coeFn_toLp
  have hm : inner ℂ g g = ((∫ x, ‖f x‖^2 : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hg] with x hx
    rw [hx, inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]
    rfl
  have hw : (inner ℂ g g).re < (inner ℂ g (localization hh hc g)).re := by
    have hi : IntegrableOn (wignerLp (k : ℝ)⁻¹ g g) (shape k) volume :=
      (wignerLp_continuous hh g g).continuousOn.integrableOn_compact hc
    have hir := integral_re hi
    simp only [RCLike.re_to_complex] at hir
    rw [hm, Complex.ofReal_re, localization_inner, ← hir]
    simp_rw [wignerLp, wigner_ae _ _ _ hg hg]
    exact hlt
  obtain ⟨s,hs,hgt⟩ := spectrum_above_one (localization_selfAdjoint hc hh) hw
  rw [← allSpectra_eq]
  exact ⟨s, ⟨k, ht, hs⟩, hgt⟩

#print axioms endpoint_failure
end Wigner.Walk
