module
public import OpposingRetainedMasks

@[expose] public section

/-! Exact weak formula on the retained rectangular spatial support,
including the two distinct d=4 dilation factors and the full temporal
weight. In particular the input is unrestricted near zero. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set Metric InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexInnerProductSpace ComplexConjugate

variable {M q R ε γ₀ : ℝ} {m : ℝ × ℝ → ℂ} {χ : ℝ → ℝ}

theorem input_disk_rescale (hM : 0 < M) (hq : 0 < q) (R : ℝ)
    (f : PhysicalH 4) (φ : Xspace 4 → ℂ) :
    (∫ y, φ y * ((diskMask R).physical 4 (q*√M)).position f y) =
      ((q^2*M:ℝ):ℂ) * ∫ y : Four, inputScale hM hq f y *
        (((diskMask R).fn (‖y‖^2):ℂ) * φ (cartY M q y)) := by
  have h := rescale_mask_input (show 0 < q^2*M by positivity) (diskMask R) f φ
  rw [Real.sqrt_mul (sq_nonneg q),Real.sqrt_sq hq.le] at h
  exact h

theorem retained_cartesian (ε s R z t : ℝ) (hM : 0 < M) (hq : 0 < q)
    (f g : PhysicalH 4) :
    ⟪g,((annularMask s R).physical 4 (√M)).position (globalShearFamily 4 ε (one_div_pos.mpr hM) (q*z,t)
      (((diskMask R).physical 4 (q*√M)).position f))⟫ =
      (((M*q:ℝ):ℂ)^2 * kernelFactor (paperB ε) M q z) *
        ∫ y : Four, inputScale hM hq f y * (∫ x : Four, conj (scaler 4 hM g x) *
          (damped (paperB ε) M q z t y x * retainedMasks s R y x)) := by
  rw [← ContinuousLinearMap.adjoint_inner_left,Cutoff.position_adjoint,
    globalShearFamily,dampedShear_exact,weyl_gaussian_columns,input_disk_rescale hM hq]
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
  change inputScale hM hq f y * (((diskMask R).fn (‖y‖^2):ℂ) *
    ((M:ℂ) * ∫ x : Four, conj (scaler 4 hM g x) *
      (((annularMask s R).fn (‖x‖^2):ℂ) * gaussianKernel (paperB ε)
        (frequency (1/M) (q*z)) t (cartX M x) (cartY M q y)))) = _
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [kernel_scaled,retainedMasks]
  unfold K
  ring

theorem retained_window (ε s z t : ℝ) (hM : 0 < M) (hq : 0 < q) (hR : 0 < R)
    (f g : PhysicalH 4) :
    ⟪g,((annularMask s R).physical 4 (√M)).position (globalShearFamily 4 ε (one_div_pos.mpr hM) (q*z,t)
      (((diskMask R).physical 4 (q*√M)).position f))⟫ =
      (((M*q:ℝ):ℂ)^2 * kernelFactor (paperB ε) M q z) *
        ∫ y in closedBall (0:Four) (2*R), inputScale hM hq f y *
          (∫ x : Four, conj (scaler 4 hM g x) *
            (damped (paperB ε) M q z t y x * retainedMasks s R y x)) := by
  rw [retained_cartesian ε s R z t hM hq]
  apply congrArg (((M*q:ℝ):ℂ)^2 * kernelFactor (paperB ε) M q z * ·)
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [mem_closedBall,dist_zero_right,not_le] at hy
  simp [retainedMasks,diskMask_zero hR hy.le]

theorem LowMask.retained_block (hm : LowMask (paperB ε) q γ₀ m)
    (hε : 0 < ε) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1) (hg : γ₀ ≤ 1)
    (hχ : Continuous χ) (j : ℕ) (s : ℝ) (hR : 0 < R) :
    DampedPairing (maskMeasure m) (paperB ε) M q (2*R)
      (fun u => u.val.1 / q) (fun u => u.val.2) (weightFactor ε M q j χ m)
      (fun _ => retainedMasks s R)
      (blockCoordinates hM hq
        (retainedBlock s R M q (block 4 ε (one_div_pos.mpr hM) M j χ m))) := by
  intro f g
  let U := scaler 4 hM
  let W := inputScale hM hq
  let x := ((diskMask R).physical 4 (q*√M)).position (W.symm f)
  let L : PhysOp 4 →L[ℂ] ℂ :=
    ((innerSL ℂ (U.symm g)).comp (((annularMask s R).physical 4 (√M)).position)).comp
      (ContinuousLinearMap.apply ℂ (PhysicalH 4) x)
  have he (H : PhysOp 4) :
      ⟪g,blockCoordinates hM hq (retainedBlock s R M q H) f⟫ = L H := by
    rw [blockCoordinates_apply]
    change ⟪g,U (((annularMask s R).physical 4 (√M)).position (H x))⟫ = ⟪U.symm g,((annularMask s R).physical 4 (√M)).position (H x)⟫
    simpa only [U.apply_symm_apply] using U.inner_map_map (U.symm g) (((annularMask s R).physical 4 (√M)).position (H x))
  rw [he,hm.apply_block hε hM hq hq' hg hχ j L]
  apply integral_congr_ae
  filter_upwards with u
  have hw := retained_window ε s (u.val.1/q) u.val.2 hM hq hR (W.symm f) (U.symm g)
  rw [mul_div_cancel₀ _ hq.ne'] at hw
  change lowWeight ε M j χ m u * ⟪U.symm g,((annularMask s R).physical 4 (√M)).position
    (globalShearFamily 4 ε (one_div_pos.mpr hM) u (((diskMask R).physical 4 (q*√M)).position (W.symm f)))⟫ = _
  rw [hw,weightFactor]
  simp only [W,U,LinearIsometryEquiv.apply_symm_apply,mul_assoc]

end Flandrin.OpposingCutoff.Small
