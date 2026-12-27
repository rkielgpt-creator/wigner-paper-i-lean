module
public import OpposingSmallFourier
public import ShearVacuumFrequencyMask
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Filter FourierTransform Real Set OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}

abbrev Cart (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Identifying the coordinate and Euclidean versions of Lebesgue L²
uses no Jacobian. -/
def cartesianView (d : ℕ) : PhysicalH d ≃ₗᵢ[ℂ] Space (Cart d) :=
  LinearIsometryEquiv.ofSurjective
    (Lp.compMeasurePreservingₗᵢ ℂ _ (PiLp.volume_preserving_ofLp (Fin d))) (by
      intro f
      refine ⟨Lp.compMeasurePreserving _ (PiLp.volume_preserving_toLp (Fin d)) f,?_⟩
      exact (Lp.compMeasurePreserving_comp_apply f
        (PiLp.volume_preserving_toLp (Fin d))
        (PiLp.volume_preserving_ofLp (Fin d))).symm.trans (Lp.compMeasurePreserving_id_apply f))

theorem cartesianView_ae (f : PhysicalH d) :
    cartesianView d f =ᵐ[volume] fun ξ : Cart d => f ξ.ofLp :=
  Lp.coeFn_compMeasurePreserving f (PiLp.volume_preserving_ofLp (Fin d))

/-- Frequency substitution for x = √R X, from angular to ordinary
Fourier coordinates. -/
def scaleFrequency (d : ℕ) (hR : 0 < R) : Xspace d ≃ₗ[ℝ] Xspace d where
  toFun := fun x => (2*π/√R) • x
  invFun := fun x => (2*π/√R)⁻¹ • x
  left_inv := fun x => inv_smul_smul₀ (by positivity : 2*π/√R ≠ 0) x
  right_inv := fun x => smul_inv_smul₀ (by positivity : 2*π/√R ≠ 0) x
  map_add' := fun x y => smul_add _ x y
  map_smul' := fun a x => smul_comm _ a x

def scaler (d : ℕ) (hR : 0 < R) : PhysicalH d ≃ₗᵢ[ℂ] Space (Cart d) :=
  (LinearIsometryEquiv.ofSurjective (forward d) (forward_surjective d)).trans
    ((spatialUnitary (scaleFrequency d hR)).trans
      ((cartesianView d).trans (Lp.fourierTransformₗᵢ (Cart d) ℂ).symm))

theorem scaler_fourier (hR : 0 < R) (f : PhysicalH d) :
    𝓕 (scaler d hR f) =
      cartesianView d (spatialVec (scaleFrequency d hR) (forward d f)) :=
  (Lp.fourierTransformₗᵢ (Cart d) ℂ).apply_symm_apply _

theorem scaler_fourier_ae (hR : 0 < R) (f : PhysicalH d) :
    ∀ᵐ ξ ∂volume, (𝓕 (scaler d hR f) : Space (Cart d)) ξ =
      (Real.sqrt (jacSpace (scaleFrequency d hR)):ℂ) *
        forward d f (scaleFrequency d hR ξ.ofLp) := by
  rw [scaler_fourier]
  filter_upwards [cartesianView_ae (spatialVec (scaleFrequency d hR) (forward d f)),
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae
      (spatialVec_ae (scaleFrequency d hR) (forward d f))] with ξ hξ h
  exact hξ.trans h

def normalized (U : PhysicalH d ≃ₗᵢ[ℂ] Space (Cart d)) (T : PhysOp d) :
    Space (Cart d) →L[ℂ] Space (Cart d) :=
  (U.toContinuousLinearEquiv.toContinuousLinearMap.comp T).comp
    U.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem normalized_apply (U : PhysicalH d ≃ₗᵢ[ℂ] Space (Cart d)) (T : PhysOp d)
    (f : Space (Cart d)) : normalized U T f = U (T (U.symm f)) := rfl

#print axioms scaler_fourier_ae
#print axioms normalized_apply
end Flandrin.OpposingCutoff.Small
