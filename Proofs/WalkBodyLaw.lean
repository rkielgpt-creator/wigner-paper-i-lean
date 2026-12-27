module
public import WalkLaw

@[expose] public section

/-!
# Uniform laws and means under affine changes of coordinates
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-17 at e006c634.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory

/-- Area measure on the body, normalized by its area. -/
def bodyLaw (K : Set ℂ) : Measure ℂ := (volume K)⁻¹ • volume.restrict K

/-- The mean of a uniform point in the body. -/
def bodyMean (K : Set ℂ) := ∫ z, z ∂bodyLaw K

theorem bodyLaw_finite {K : Set ℂ} (hk : IsCompact K) (hv : 0 < volume K) :
    IsProbabilityMeasure (bodyLaw K) := by
  constructor
  rw [bodyLaw, smul_apply, smul_eq_mul, Measure.restrict_apply_univ,
    ENNReal.inv_mul_cancel hv.ne' hk.measure_ne_top]

/-- The Jacobian of the affine map cancels in the normalized law. -/
theorem bodyLaw_map {K : Set ℂ} (hk : IsCompact K) (hv : 0 < volume K)
    (A : ℂ ≃ₗ[ℝ] ℂ) (b : ℂ) :
    (bodyLaw K).map (fun z => A z + b) = bodyLaw ((fun z => A z + b) '' K) := by
  let f := fun z => A z + b
  let c := ENNReal.ofReal |(LinearMap.det (A : ℂ →ₗ[ℝ] ℂ))⁻¹|
  have he : MeasurableEmbedding f :=
    (A.toContinuousLinearEquiv.toHomeomorph.trans (Homeomorph.addRight b)).measurableEmbedding
  have hA : MeasurePreserving A volume (c • volume) :=
    ⟨A.toContinuousLinearEquiv.continuous.measurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar volume A.isUnit_det'.ne_zero⟩
  have hf : MeasurePreserving f volume (c • volume) :=
    ((measurePreserving_add_right volume b).smul_measure c).comp hA
  have hvol : volume K = c * volume (f '' K) := by
    simpa only [Set.preimage_image_eq _ he.injective, smul_apply, smul_eq_mul] using
      hf.measure_preimage_emb he (f '' K)
  have hnorm : (volume K)⁻¹ * c = (volume (f '' K))⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    rw [mul_assoc, ← hvol, ENNReal.inv_mul_cancel hv.ne' hk.measure_ne_top]
  change (bodyLaw K).map f = bodyLaw (f '' K)
  rw [bodyLaw, bodyLaw, Measure.map_smul _ he.measurable.aemeasurable,
    (hf.restrict_image_emb he K).map_eq, Measure.restrict_smul, smul_smul, hnorm]

/-- Taking means commutes with every invertible affine change of coordinates. -/
theorem bodyMean_map {K : Set ℂ} (hk : IsCompact K) (hv : 0 < volume K)
    (A : ℂ ≃ₗ[ℝ] ℂ) (b : ℂ) :
    bodyMean ((fun z => A z + b) '' K) = A (bodyMean K) + b := by
  let _ := bodyLaw_finite hk hv
  have hA : Continuous A := A.toContinuousLinearEquiv.continuous
  have hAi : Integrable A (bodyLaw K) :=
    (hA.continuousOn.integrableOn_compact hk).smul_measure (ENNReal.inv_ne_top.mpr hv.ne')
  rw [bodyMean, ← bodyLaw_map hk hv A b,
    integral_map (φ := fun z => A z + b) (f := fun z => z)
      (hA.add continuous_const).aemeasurable continuous_id.aestronglyMeasurable,
    integral_add hAi (integrable_const b)]
  simp only [integral_const, probReal_univ, one_smul]
  exact congrArg (· + b) (A.toContinuousLinearEquiv.integral_comp_comm (μ := bodyLaw K) id)

#print axioms bodyLaw_finite
#print axioms bodyLaw_map
#print axioms bodyMean_map
end Wigner.Walk
