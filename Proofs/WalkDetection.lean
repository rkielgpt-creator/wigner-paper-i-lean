module
public import WalkCutoff
public import WalkOverlap
public import WalkProbeLimit
public import WalkMask
public import WalkRayleigh
public import LocalizationSymmetry

@[expose] public section

/-!
# Interior coherent detection of the upper spectral edge

OUR-ADAPTATION by Ryan Kielhorn's Lean team of walk.tex 93-112 at
d453a6b7 on Account 5's physical localization operator.
-/

noncomputable section
namespace Wigner.Walk
open Wigner.Fock Wigner.Strip.Interior
open scoped ContinuousFunctionalCalculus
private abbrev real_cfc_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    ContinuousFunctionalCalculus ℝ (H →L[ℂ] H) IsSelfAdjoint := inferInstance

local instance : ContinuousFunctionalCalculus ℝ (WaveSpace →L[ℂ] WaveSpace) IsSelfAdjoint :=
  real_cfc_inner

theorem one_le_uniform_upper {K : Set ℂ} (hk : IsCompact K) (hne : (interior K).Nonempty)
    {b : ℝ} (hb : ∀ {h : ℝ} (hh : 0 < h), ∀ x ∈ spectrum ℝ (localization hh hk), x ≤ b) :
    1 ≤ b := by
  obtain ⟨z, hz⟩ := hne
  apply le_of_tendsto (probe_limit hk hz)
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
  rw [dite_eq_left ht]
  apply rayleigh_le_upper (localization_selfAdjoint hk _) (hb _)
  simp [probe, (hermiteLp_orthonormal _).norm_eq_one]

theorem probe_detects {K : Set ℂ} (hk : IsCompact K) (hne : (interior K).Nonempty)
    {h : ℝ} (hh : 0 < h)
    {r : ℝ} (hr : 0 < r) (hrA : r < sSup (spectrum ℝ (localization hh hk))) :
    ∃ (μ : ℝ) (u : WaveSpace) (z : ℂ) (ψ : ℝ → ℝ), r < μ ∧ ‖u‖ = 1 ∧
      localization hh hk u = μ • u ∧ z ∈ interior K ∧ inner ℂ (probe hh z) u ≠ 0 ∧
      ψ μ = 1 ∧ Continuous ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Set.Ioi r ∧ (∀ s, 0 ≤ ψ s) ∧ (∀ s, ψ s ≤ 1) ∧
      0 < (inner ℂ (probe hh z) (cfc ψ (localization hh hk) (probe hh z))).re := by
  obtain ⟨μ, hμ, u, hu, he⟩ := exists_unit_eigenvector_above (mask_compact_norm hh hk).1 hr hrA
  obtain ⟨z, hz, hzu⟩ := probe_overlap hh isOpen_interior hne
    (norm_ne_zero_iff.mp (hu ▸ one_ne_zero : ‖u‖ ≠ 0))
  obtain ⟨ψ, hψ, hcomp, hsupp, hn, hle, hfix⟩ := exists_edge_cutoff hμ
  exact ⟨μ, u, z, ψ, hμ, hu, he, hz, hzu, hfix, hψ, hcomp, hsupp, hn, hle, cfc_cutoff_pos
    (localization_selfAdjoint hk hh) he hzu hψ hn hfix⟩

#print axioms one_le_uniform_upper
#print axioms probe_detects
end Wigner.Walk
