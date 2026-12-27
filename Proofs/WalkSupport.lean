module
public import WalkJoint
public import WalkPositive

@[expose] public section

/-!
# A positive cutoff average for every subcritical positive threshold

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 93-119 at 5460dd1c. We use the union of real spectra
without an a priori finiteness hypothesis.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Wigner.Fock Wigner.Strip.Interior

variable {K : Set ℂ}

def allSpectra (hk : IsCompact K) : Set ℝ :=
  {s | ∃ t : ℝ, ∃ ht : 0 < t, s ∈ spectrum ℝ (localization (inv_pos.mpr ht) hk)}

theorem allSpectra_upper (hk : IsCompact K) (hne : (interior K).Nonempty)
    (b : ℝ) (hb : ∀ s ∈ allSpectra hk, s ≤ b) : 1 ≤ b := by
  apply one_le_uniform_upper hk hne
  intro h hh s hs
  apply hb s
  exact ⟨h⁻¹, inv_pos.mpr hh, by simpa only [inv_inv] using hs⟩

theorem unit_probe {h : ℝ} (hh : 0 < h) (z : ℂ) : ‖probe hh z‖ = 1 := by
  simp [probe, (hermiteLp_orthonormal _).norm_eq_one]

theorem expectation_range (hk : IsCompact K) {ψ : ℝ → ℝ} (hp : Continuous ψ)
    (hn : ∀ s, 0 ≤ ψ s) (hle : ∀ s, ψ s ≤ 1) (p : ℝ × ℂ) :
    expectation hk ψ p ∈ Set.Icc (0 : ℝ) 1 := by
  rcases p with ⟨t,z⟩
  by_cases ht : 0 < t
  · rw [expectation_at hk ψ ht]
    exact cutoff_range (localization_selfAdjoint hk _) hp hn hle (unit_probe _ z)
  · simp [expectation, ht]

theorem positive_cutoff_average (hk : IsCompact K) (hK : volume K = ENNReal.ofReal π)
    (hne : (interior K).Nonempty) {r : ℝ} (hr : 0 < r) (hs : ∃ s ∈ allSpectra hk, r < s) :
    ∃ ψ : ℝ → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioi r ∧
      (∀ s, 0 ≤ ψ s) ∧ (∀ s, ψ s ≤ 1) ∧
      Integrable (expectation hk ψ) (scaleLaw.prod (uniformPoint K)) ∧
      0 < ∫ p, expectation hk ψ p ∂scaleLaw.prod (uniformPoint K) := by
  obtain ⟨s, ⟨t,ht,hst⟩, hrs⟩ := hs
  have hb : BddAbove (spectrum ℝ (localization (inv_pos.mpr ht) hk)) :=
    ⟨_, fun _ h => (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem h)⟩
  obtain ⟨μ, u, z, ψ, _, _, _, hz, _, _, hp, hc, hsupp, hn, hle, hpos⟩ :=
    probe_detects hk hne (inv_pos.mpr ht) hr (hrs.trans_le (le_csSup hb hst))
  have hcont := continuous_expectation hk hp
  have hrange := expectation_range hk hp hn hle
  refine ⟨ψ,hp,hc,hsupp,hn,hle,scalePoint_integrable hK hcont hrange,
    scalePoint_integral_pos hk hK hcont hrange ht hz ?_⟩
  rw [expectation_at hk ψ ht]
  exact hpos

#print axioms allSpectra_upper
#print axioms positive_cutoff_average
end Wigner.Walk
