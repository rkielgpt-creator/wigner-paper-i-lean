module
public import OpposingSmallNormalize

@[expose] public section

noncomputable section
namespace Flandrin.OpposingCutoff.Small
open FixedCount Complex MeasureTheory Filter FourierTransform Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open scoped SchwartzMap RealInnerProductSpace Real

variable {d : ℕ} {R q r L : ℝ}

/-- The output coordinate change x = √R X. -/
def scalePosition (d : ℕ) (hR : 0 < R) : Xspace d ≃ₗ[ℝ] Xspace d where
  toFun := fun x => (√R) • x
  invFun := fun x => (√R)⁻¹ • x
  left_inv := fun x => inv_smul_smul₀ (Real.sqrt_pos.mpr hR).ne' x
  right_inv := fun x => smul_inv_smul₀ (Real.sqrt_pos.mpr hR).ne' x
  map_add' := fun x y => smul_add _ x y
  map_smul' := fun a x => smul_comm _ a x

def positionScaler (d : ℕ) (hR : 0 < R) : PhysicalH d ≃ₗᵢ[ℂ] Space (Cart d) :=
  (spatialUnitary (scalePosition d hR)).trans (cartesianView d)

theorem positionScaler_ae (hR : 0 < R) (f : PhysicalH d) :
    ∀ᵐ x ∂volume, positionScaler d hR f x =
      (Real.sqrt (jacSpace (scalePosition d hR)):ℂ) * f ((√R) • x.ofLp) := by
  filter_upwards [cartesianView_ae (spatialVec (scalePosition d hR) f),
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae
      (spatialVec_ae (scalePosition d hR) f)] with x hx h
  exact hx.trans h

def scaledTest (hR : 0 < R) (f : 𝓢(Xspace d,ℂ)) : 𝓢(Cart d,ℂ) :=
  let A := scalePosition d hR
  WignerPaperIFixedPacket.liftFromCoordinates d ((Real.sqrt (jacSpace A) : ℂ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ A.toContinuousLinearEquiv f)

theorem scaledTest_lp (hR : 0 < R) (f : 𝓢(Xspace d,ℂ)) :
    positionScaler d hR (f.toLp 2 volume) = (scaledTest hR f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [positionScaler_ae hR (f.toLp 2 volume),
    (PiLp.volume_preserving_ofLp (Fin d)).quasiMeasurePreserving.ae
      ((spatial_nonsingular (scalePosition d hR)).ae (f.coeFn_toLp (p:=2) (by norm_num) volume)),
    (scaledTest hR f).coeFn_toLp (p:=2) (by norm_num) volume] with x hx hf hg
  change f.toLp 2 volume ((√R) • x.ofLp) = f ((√R) • x.ofLp) at hf
  rw [hx,hf,hg]
  rfl

#print axioms scaledTest_lp
end Flandrin.OpposingCutoff.Small
