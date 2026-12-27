module
public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

@[expose] public section

/-!
# Planar dilation and unitary invariance of the spectrum

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 33-41 and walk.tex 112-116 at d453a6b7.
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory

/-- Positive dilation of a planar set multiplies the area element by `b²`. -/
theorem area_scale {b : ℝ} (hb : 0 < b) (K : Set ℂ) (F : ℂ → ℂ) :
    (∫ z in (fun z : ℂ => b • z) '' K, F z) = (b : ℂ)^2 * ∫ z in K, F (b • z) := by
  rw [Measure.setIntegral_comp_smul_of_pos volume F K hb, Complex.finrank_real_complex,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow,
    mul_inv_cancel_left₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hb.ne'))]
  rfl

/-- Unitary intertwining preserves the real spectrum, by conjugation of
the operator algebra and restriction of the complex spectrum to the real line. -/
theorem spectrum_unitary {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U : H ≃ₗᵢ[ℂ] H) (A B : H →L[ℂ] H)
    (he : ∀ f, B (U f) = U (A f)) : spectrum ℝ B = spectrum ℝ A := by
  have hB : B = U.conjStarAlgEquiv A := by
    ext f
    rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, ← he, U.apply_symm_apply]
  rw [hB, ← spectrum.preimage_algebraMap ℂ, AlgEquiv.spectrum_eq U.conjStarAlgEquiv,
    spectrum.preimage_algebraMap]

#print axioms area_scale
#print axioms spectrum_unitary
end Wigner.Walk
