module
public import WalkNormalizeArea
public import WalkWhitening

@[expose] public section

/-!
# Affine changes of the normalized planar body

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-17 at e006c634.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real

private lemma normalizeFactor_eq_image (K : Set ℂ) (L : ℂ ≃ₗ[ℝ] ℂ) :
    normalizeFactor K L = √(π / (volume (L '' K)).toReal) := by
  change normalizeFactor K L = √(π / (volume (L.toLinearMap '' K)).toReal)
  rw [Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _), normalizeFactor]

/-- Centering removes the translation. The two whitened images have the same
area, so normalization preserves the orthogonal relation between them. -/
theorem normalizedBody_map {K : Set ℂ} (hk : IsCompact K) (m b : ℂ)
    (L R A : ℂ ≃ₗ[ℝ] ℂ) (C : Module.End ℝ ℂ)
    (hL : L.toLinearMap * C * LinearMap.adjoint L.toLinearMap = 1)
    (hR : R.toLinearMap * (A.toLinearMap * C * LinearMap.adjoint A.toLinearMap) *
      LinearMap.adjoint R.toLinearMap = 1) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, normalizedBody ((fun z => A z + b) '' K) R (A m + b) =
      e '' normalizedBody K L m := by
  obtain ⟨e, he⟩ := whitening_orthogonal L R A C hL hR
  have himage : R '' ((fun z => A z + b) '' K) =
      (fun z => z + R b) '' (e '' (L '' K)) := by
    simp only [Set.image_image, map_add, he]
  have hc : Continuous L := L.toContinuousLinearEquiv.continuous
  have hm := ((hk.image hc).image e.continuous).measurableSet
  have hv : volume (e '' (L '' K)) = volume (L '' K) := by
    rw [← e.measurePreserving.measure_preimage hm.nullMeasurableSet,
      Set.preimage_image_eq _ e.injective]
  have hf : normalizeFactor ((fun z => A z + b) '' K) R = normalizeFactor K L := by
    rw [normalizeFactor_eq_image, normalizeFactor_eq_image, himage, Set.image_add_right,
      measure_preimage_add_right, hv]
  refine ⟨e, ?_⟩
  simp only [normalizedBody, Set.image_image, hf, add_sub_add_right_eq_sub, map_smul, he,
    ← map_sub A]

#print axioms normalizedBody_map

end Wigner.Walk
