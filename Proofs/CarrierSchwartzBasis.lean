module
public import CarrierMoving
public import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

@[expose] public section

/-! # Moving negative basis for a finite-index Schwartz form -/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology
open scoped ComplexConjugate SchwartzMap

/-- Compactly supported Schwartz vectors suffice as the fixed input
to the smoothing operators. The coefficient bound is independent of
the width, for all sufficiently small positive widths. -/
theorem moving_negative_basis {k : ℕ} {B : 𝓢(ℝ, ℂ) →ₗ[ℂ] 𝓢(ℝ, ℂ) →ₗ⋆[ℂ] ℂ}
    (hk : IndexLE B k) (hB : ∀ u v, B v u = conj (B u v))
    (hc : Continuous (fun t : 𝓢(ℝ, ℂ) × 𝓢(ℝ, ℂ) => B t.1 t.2))
    (S : ℝ → 𝓢(ℝ, ℂ) → 𝓢(ℝ, ℂ))
    (hs : ∀ e : 𝓢(ℝ, ℂ), HasCompactSupport (e : ℝ → ℂ) →
      Tendsto (fun σ => S σ e) (𝓝[>] 0) (𝓝 e)) :
    ∃ n : ℕ, n ≤ k ∧ IndexLE B n ∧ ∃ (e : Fin n → 𝓢(ℝ, ℂ)) (C : ℝ), 0 < C ∧
      (∀ i, HasCompactSupport (e i : ℝ → ℂ)) ∧ ∀ᶠ σ : ℝ in 𝓝[>] 0,
      ∃ a : Fin n → Fin n → ℂ, (∀ i j, ‖a i j‖ ≤ C) ∧ ∀ i j,
        B (∑ r, a i r • S σ (e r)) (∑ r, a j r • S σ (e r)) =
          if i = j then -1 else 0 :=
  moving_negative_basis_of_dense hk hB hc SchwartzMap.dense_hasCompactSupport S hs

#print axioms moving_negative_basis

/-- The fixed inputs of the moving basis are all supported on a common
interval, which can subsequently be enlarged arbitrarily. -/
theorem compact_interval_eventually {n : ℕ} {e : Fin n → 𝓢(ℝ,ℂ)}
    (he : ∀ i, HasCompactSupport (e i : ℝ → ℂ)) :
    ∀ᶠ a : ℝ in atTop, ∀ i, Function.support (e i : ℝ → ℂ) ⊆ Set.Icc (-a) a := by
  refine eventually_all.mpr fun i => ?_
  have hc : IsCompact (tsupport (e i : ℝ → ℂ)) := he i
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  filter_upwards [eventually_ge_atTop R] with a ha
  intro x hx
  have hb := hR x (subset_tsupport _ hx)
  rw [id_eq,Real.norm_eq_abs] at hb
  exact abs_le.mp (hb.trans ha)

#print axioms compact_interval_eventually
end Wigner.NegativeCorrection
