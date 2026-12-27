module
public import OpposingWideJoint

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingGlobal Flandrin.OpposingCutoff.Small
open Flandrin.InverseCutoff Flandrin.OpposingGlobal.Swap
open scoped Real ComplexConjugate ComplexInnerProductSpace

theorem wide_outside_apply (a b r : ℝ) (f : PhysicalH 4) :
    f - ((annularMask a b).physical 4 r).position f =
      ((wideOutside a b).physical 4 r).position f := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub f (((annularMask a b).physical 4 r).position f),
    ((annularMask a b).physical 4 r).position_ae f,((wideOutside a b).physical 4 r).position_ae f]
      with x hs hm hn
  rw [hs,Pi.sub_apply,hm,hn]
  simp only [EnergyMask.physical,wideOutside,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem wide_output_rescale {R : ℝ} (hR : 0 < R) (g : PhysicalH 4)
    (φ : Xspace 4 → ℂ) :
    (∫ x, conj (g x) * φ x) = (R:ℂ) * ∫ X : Four, conj (scaler 4 hR g X) * φ (cartX R X) := by
  rw [rescale_four hR,sq,mul_assoc,← integral_const_mul]
  apply congrArg ((R:ℂ) * ·)
  apply integral_congr_ae
  filter_upwards [scaler_four_ae hR g] with X hx
  rw [hx,map_mul,Complex.conj_ofReal,mul_assoc]
  rfl

theorem wide_cartesian_pair {R q : ℝ} (hR : 0 < R) (hq : 0 < q) (e a b τ t : ℝ)
    (f g : PhysicalH 4) :
    ⟪g,globalShearFamily 4 e (one_div_pos.mpr hR) (τ,t)
      (f - ((annularMask a b).physical 4 (q*√R)).position f)⟫ =
    ((R*q:ℝ):ℂ)^2 * ∫ Y, ∫ X, wideTest a b (inputScale hR hq f) (scaler 4 hR g) (Y,X) *
      gaussianKernel (shearB e) (frequency (1/R) τ) t (cartX R X) (cartY R q Y) := by
  rw [wide_outside_apply,globalShearFamily,dampedShear_exact,weyl_gaussian_columns]
  let φ (y : Xspace 4) := ∫ x, conj (g x) *
    gaussianKernel (shearB e) (frequency (1/R) τ) t x y
  have hi := rescale_mask_input (show 0 < q^2*R by positivity) (wideOutside a b) f φ
  rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq.le] at hi
  have hr : ((R*q:ℝ):ℂ)^2 = ((q^2*R:ℝ):ℂ) * (R:ℂ) := by push_cast; ring
  change (∫ y, φ y * ((wideOutside a b).physical 4 (q*√R)).position f y) = _
  rw [hi,hr,mul_assoc,←integral_const_mul (R:ℂ)]
  apply congrArg (((q^2*R:ℝ):ℂ) * ·)
  apply integral_congr_ae
  filter_upwards with Y
  change inputScale hR hq f Y * (((wideOutside a b).fn (‖Y‖^2):ℂ) * φ (cartY R q Y)) = _
  unfold φ
  rw [wide_output_rescale hR]
  simp only [←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with X
  dsimp only [wideTest]
  ring

#print axioms wide_outside_apply
#print axioms wide_output_rescale
#print axioms wide_cartesian_pair
end Wigner.Opposing.Tube
