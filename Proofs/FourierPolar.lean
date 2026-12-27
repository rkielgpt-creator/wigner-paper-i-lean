module
public import SignedPolar
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

@[expose] public section

/-!
Bilinear Fourier inversion in signed polar coordinates. The two factors
are not conjugated, so the test transform is evaluated at the opposite point.
-/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Set Topology FourierTransform
open scoped SchwartzMap

private theorem plane_transform_cont {a : ℂ → ℂ} (ha : Integrable a) :
    Continuous (𝓕 a) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
    (innerSL ℝ).continuous₂ ha

theorem plane_fourier_polar {a φ : ℂ → ℂ} (ha : Integrable a) (hc : Continuous φ)
    (hp : Integrable φ) (hf : Integrable (𝓕 φ)) :
    let G := fun t r => (|r| : ℝ) * (𝓕 a (circleMap 0 r t) * 𝓕 φ (-circleMap 0 r t))
    (∀ᵐ t ∂volume.restrict (Ioo (-π) π), Integrable (G t)) ∧
    IntegrableOn (fun t => ∫ r, G t r) (Ioo (-π) π) ∧
    (∫ t in Ioo (-π) π, ∫ r, G t r) = 2 * ∫ z, a z * φ z := by
  let F := fun z => 𝓕 a z * 𝓕 φ (-z)
  have hF : Continuous F := (plane_transform_cont ha).mul
    ((plane_transform_cont hp).comp continuous_neg)
  have hI : Integrable F := hf.comp_neg.bdd_mul (plane_transform_cont ha).aestronglyMeasurable
    (Eventually.of_forall (Real.norm_fourier_le_integral_norm a))
  have hflip : Integrable (𝓕⁻ φ) := by
    simpa only [show 𝓕⁻ φ = fun z => 𝓕 φ (-z) from funext (fourierInv_eq_fourier_neg φ)]
      using hf.comp_neg
  have hpair : (∫ z, 𝓕 a z * 𝓕⁻ φ z) = ∫ z, a z * 𝓕 (𝓕⁻ φ) z := by
    simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip
      (ContinuousLinearMap.mul ℂ ℂ) (L := innerₗ ℂ)
      continuous_fourierChar continuous_inner ha hflip
  rw [hc.fourier_fourierInv_eq hp hf] at hpair
  simp_rw [fourierInv_eq_fourier_neg] at hpair
  obtain ⟨h1, h2, h3⟩ := signed_polar hF hI
  exact ⟨h1, h2, h3.trans (congrArg (fun w : ℂ => 2 * w) hpair)⟩

#print axioms plane_fourier_polar
end Wigner.Fock
