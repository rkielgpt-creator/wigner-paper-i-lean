module
public import WalkCovPositive
public import WalkNormalizeMap
public import WalkInvariant

@[expose] public section

/-!
# Canonical planar normalization and affine invariance of all walk coefficients
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-17 at e006c634.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Filter Topology
variable {K : Set ℂ}

/-- The manuscript's L, constructed from the original uniform law. -/
def isotropicBody (hk : IsCompact K) (hi : (interior K).Nonempty) :=
  normalizedBody K (whitening hk hi) (bodyMean K)

theorem isotropicBody_formula (hk : IsCompact K) (hi : (interior K).Nonempty)
    (hv : 0 < volume K) :
    isotropicBody hk hi =
      (fun z => √(π * √(LinearMap.det (bodyCov hk hv)) / (volume K).toReal) •
        whitening hk hi (z - bodyMean K)) '' K := by
  unfold isotropicBody normalizedBody
  rw [normalizeFactor_of_whitening K _ _ (whitening_spec hk hi hv).2.2]

theorem isotropicBody_volume (hk : IsCompact K) (hi : (interior K).Nonempty) :
    volume (isotropicBody hk hi) = ENNReal.ofReal π :=
  volume_normalizedBody hk (volume.measure_pos_of_nonempty_interior hi) _ _

theorem isotropicBody_compact (hk : IsCompact K) (hi : (interior K).Nonempty) :
    IsCompact (isotropicBody hk hi) := isCompact_normalizedBody hk _ _

theorem isotropicBody_interior (hk : IsCompact K) (hi : (interior K).Nonempty) :
    (interior (isotropicBody hk hi)).Nonempty :=
  interior_nonempty_normalizedBody hk hi _ _

theorem affine_compact (hk : IsCompact K) (A : ℂ ≃ₗ[ℝ] ℂ) (b : ℂ) :
    IsCompact ((fun z => A z + b) '' K) :=
  hk.image (A.toContinuousLinearEquiv.continuous.add continuous_const)

theorem affine_interior (hi : (interior K).Nonempty) (A : ℂ ≃ₗ[ℝ] ℂ) (b : ℂ) :
    (interior ((fun z => A z + b) '' K)).Nonempty := by
  have hop : IsOpenMap (fun z => A z + b) :=
    (isOpenMap_add_right b).comp A.toContinuousLinearEquiv.isOpenMap
  exact (hi.image _).mono (hop.image_interior_subset K)

theorem isotropicBody_affine (hk : IsCompact K) (hi : (interior K).Nonempty)
    (A : ℂ ≃ₗ[ℝ] ℂ) (b : ℂ) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, isotropicBody (affine_compact hk A b) (affine_interior hi A b) =
      e '' isotropicBody hk hi := by
  have hv := volume.measure_pos_of_nonempty_interior hi
  have hp := volume.measure_pos_of_nonempty_interior (affine_interior hi A b)
  have hR := (whitening_spec (affine_compact hk A b) (affine_interior hi A b) hp).2.2
  rw [bodyCov_map hk hv A b _ hp] at hR
  unfold isotropicBody
  rw [bodyMean_map hk hv A b]
  exact normalizedBody_map hk _ b _ _ A _ (whitening_spec hk hi hv).2.2 hR

/-- The same orthogonal change works at every order, including order zero. -/
theorem affine_walk_invariants (hk : IsCompact K) (hi : (interior K).Nonempty)
    (A : ℂ ≃ₗ[ℝ] ℂ) (b : ℂ) :
    (∀ k : ℕ, walkCoeff (isotropicBody (affine_compact hk A b) (affine_interior hi A b)) k =
      walkCoeff (isotropicBody hk hi) k) ∧
    (∀ n : ℕ, geometricTest (walkLaw (isotropicBody (affine_compact hk A b)
      (affine_interior hi A b))) n = geometricTest (walkLaw (isotropicBody hk hi)) n) := by
  obtain ⟨e,he⟩ := isotropicBody_affine hk hi A b
  rw [he]
  have h := walkCoeff_orthogonal (isotropicBody_compact hk hi) (isotropicBody_volume hk hi) e
  exact ⟨h, geometricTest_coeff_eq h⟩

#print axioms isotropicBody_formula
#print axioms isotropicBody_affine
#print axioms affine_walk_invariants
end Wigner.Walk
