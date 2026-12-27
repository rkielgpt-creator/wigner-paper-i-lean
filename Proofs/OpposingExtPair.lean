module
public import OpposingExtFubini

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

theorem exterior_cartesian_pair {M q : ℝ} (hM : 0 < M) (hq : 0 < q)
    (e τ t : ℝ) (P Q : EnergyMask) (f g : PhysicalH 4) :
    ⟪g,(P.physical 4 (√M)).position (globalShearFamily 4 e (one_div_pos.mpr hM) (τ,t)
      ((Q.physical 4 (q*√M)).position f))⟫ =
    ((M*q:ℝ):ℂ)^2 * ∫ Y, ∫ X, exteriorTest P Q (inputScale hM hq f) (scaler 4 hM g) (Y,X) *
      gaussianKernel (shearB e) (Wigner.Opposing.Tube.frequency (1/M) τ) t
        (cartX M X) (cartY M q Y) := by
  rw [← ContinuousLinearMap.adjoint_inner_left,Cutoff.position_adjoint,
    globalShearFamily,dampedShear_exact,weyl_gaussian_columns]
  let φ (y : Xspace 4) := ∫ x, conj ((P.physical 4 (√M)).position g x) *
    gaussianKernel (shearB e) (Wigner.Opposing.Tube.frequency (1/M) τ) t x y
  have hi := rescale_mask_input (show 0 < q^2*M by positivity) Q f φ
  rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq.le] at hi
  have hr : ((M*q:ℝ):ℂ)^2 = ((q^2*M:ℝ):ℂ) * (M:ℂ) := by push_cast; ring
  change (∫ y, φ y * (Q.physical 4 (q*√M)).position f y) = _
  rw [hi,hr,mul_assoc,←integral_const_mul (M:ℂ)]
  apply congrArg (((q^2*M:ℝ):ℂ) * ·)
  apply integral_congr_ae
  filter_upwards with Y
  change inputScale hM hq f Y * ((Q.fn (‖Y‖^2):ℂ) * φ (cartY M q Y)) = _
  unfold φ
  rw [rescale_mask_output hM]
  change inputScale hM hq f Y * ((Q.fn (‖Y‖^2):ℂ) *
    ((M:ℂ) * ∫ X : Four, conj (scaler 4 hM g X) *
      ((P.fn (‖X‖^2):ℂ) * gaussianKernel (shearB e)
        (Wigner.Opposing.Tube.frequency (1/M) τ) t (cartX M X) (cartY M q Y)))) = _
  simp only [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  dsimp only [exteriorTest]
  ring

#print axioms exterior_cartesian_pair
end Flandrin.OpposingShell
