module
public import OpposingSmallKernel
public import OpposingSmallRescale
public import OpposingSmallActual

@[expose] public section

/-! The weak formula for the two-sided position truncation of the
actual four-dimensional operator. The two dilations are different. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Metric InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube
open scoped ComplexInnerProductSpace ComplexConjugate

variable {M q R : ℝ}

def inputScale (hM : 0 < M) (hq : 0 < q) :=
  scaler 4 (show 0 < q^2*M by positivity)

theorem annular_rescale (hM : 0 < M) (hq : 0 < q) (a R : ℝ)
    (f : PhysicalH 4) (φ : Xspace 4 → ℂ) :
    (∫ y, φ y * annularPosition a R M q f y) =
      ((q^2*M:ℝ):ℂ) * ∫ y : Four, inputScale hM hq f y *
        (((annularMask a R).fn (‖y‖^2):ℂ) * φ (cartY M q y)) := by
  have h := rescale_mask_input (show 0 < q^2*M by positivity) (annularMask a R) f φ
  rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq.le] at h
  exact h

theorem paired_cartesian (ε s a R z t : ℝ) (hM : 0 < M) (hq : 0 < q)
    (f g : PhysicalH 4) :
    ⟪g,diskPosition s M (globalShearFamily 4 ε (one_div_pos.mpr hM) (q*z,t)
      (annularPosition a R M q f))⟫ =
      (((M*q:ℝ):ℂ)^2 * kernelFactor (paperB ε) M q z) *
        ∫ y : Four, inputScale hM hq f y * (∫ x : Four, conj (scaler 4 hM g x) *
          (damped (paperB ε) M q z t y x * spatialMasks s a R y x)) := by
  rw [diskPosition,← ContinuousLinearMap.adjoint_inner_left,Cutoff.position_adjoint,
    globalShearFamily,dampedShear_exact,weyl_gaussian_columns,annular_rescale hM hq]
  let K := kernelFactor (paperB ε) M q z
  have he : ((M*q:ℝ):ℂ)^2 * K = ((q^2*M:ℝ):ℂ) * ((M:ℂ) * K) := by
    push_cast
    ring
  rw [he,mul_assoc ((q^2*M:ℝ):ℂ) ((M:ℂ)*K)]
  apply congrArg (((q^2*M:ℝ):ℂ) * ·)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  rw [rescale_mask_output hM]
  change inputScale hM hq f y * (((annularMask a R).fn (‖y‖^2):ℂ) *
    ((M:ℂ) * ∫ x : Four, conj (scaler 4 hM g x) *
      (((diskMask (s/2)).fn (‖x‖^2):ℂ) * gaussianKernel (paperB ε)
        (frequency (1/M) (q*z)) t (cartX M x) (cartY M q y)))) = _
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [kernel_scaled,spatialMasks]
  unfold K
  ring

theorem paired_window (ε s a z t : ℝ) (hM : 0 < M) (hq : 0 < q) (hR : 0 < R)
    (f g : PhysicalH 4) :
    ⟪g,diskPosition s M (globalShearFamily 4 ε (one_div_pos.mpr hM) (q*z,t)
      (annularPosition a R M q f))⟫ =
      (((M*q:ℝ):ℂ)^2 * kernelFactor (paperB ε) M q z) *
        ∫ y in closedBall (0:Four) (2*R), inputScale hM hq f y *
          (∫ x : Four, conj (scaler 4 hM g x) *
            (damped (paperB ε) M q z t y x * spatialMasks s a R y x)) := by
  rw [paired_cartesian ε s a R z t hM hq]
  apply congrArg (((M*q:ℝ):ℂ)^2 * kernelFactor (paperB ε) M q z * ·)
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [mem_closedBall,dist_zero_right,not_le] at hy
  simp [spatialMasks,annularMask_outer a hR hy.le]

#print axioms annular_rescale
#print axioms paired_cartesian
#print axioms paired_window
end Flandrin.OpposingCutoff.Small
