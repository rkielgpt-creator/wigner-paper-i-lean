module
public import OpposingSmallWeight
public import OpposingSmallWeyl

@[expose] public section

/-! Prop. 6.1, small output. Conjugate each side with its own
position dilation. Keep the original mask and both weight factors. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexInnerProductSpace

variable {ε M q γ₀ s a R C : ℝ} {m : ℝ × ℝ → ℂ} {j : ℕ} {χ : ℝ → ℝ}

def maskedBlock (s a R M q : ℝ) (H : PhysOp 4) : PhysOp 4 :=
  ((diskPosition s M).comp H).comp (annularPosition a R M q)

def blockCoordinates (hM : 0 < M) (hq : 0 < q) (B : PhysOp 4) :
    Space Four →L[ℂ] Space Four :=
  ((scaler 4 hM).toContinuousLinearEquiv.toContinuousLinearMap.comp B).comp
    (inputScale hM hq).symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem blockCoordinates_apply (hM : 0 < M) (hq : 0 < q) (B : PhysOp 4) (f : Space Four) :
    blockCoordinates hM hq B f = scaler 4 hM (B ((inputScale hM hq).symm f)) := rfl

def weightFactor (ε M q : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ)
    (u : Function.support m) :=
  lowWeight ε M j χ m u * (((M*q:ℝ):ℂ)^2 * kernelFactor (paperB ε) M q (u.val.1/q))

theorem LowMask.weightFactor_bound (hm : LowMask (paperB ε) q γ₀ m)
    (hM : 0 < M) (hq : 0 < q) (hC : 0 ≤ C)
    (hc : ∀ p, ‖lowWeight ε M j χ m p‖ ≤ C) (u : Function.support m) :
    ‖weightFactor ε M q j χ m u‖ ≤ C * (q^2)⁻¹ * (1/2:ℝ)^0 * (M*q)^2 := by
  have hz : u.val.1 / q ∈ times := (hm.band u.val u.property).1
  have hk := kernelFactor_bound (shearB_one_le ε) M hq hz
  rw [weightFactor,norm_mul,norm_mul,norm_pow,Complex.norm_of_nonneg (mul_pos hM hq).le,
    pow_zero,mul_one,mul_right_comm C,mul_assoc]
  exact mul_le_mul (hc _) (mul_le_mul_of_nonneg_left hk (sq_nonneg _)) (by positivity) hC

theorem LowMask.damped_block (hm : LowMask (paperB ε) q γ₀ m)
    (hε : 0 < ε) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1) (hg : γ₀ ≤ 1)
    (hχ : Continuous χ) (j : ℕ) (s a : ℝ) (hR : 0 < R) :
    DampedPairing (maskMeasure m) (paperB ε) M q (2*R)
      (fun u => u.val.1 / q) (fun u => u.val.2) (weightFactor ε M q j χ m)
      (fun _ => spatialMasks s a R)
      (blockCoordinates hM hq
        (maskedBlock s a R M q (block 4 ε (one_div_pos.mpr hM) M j χ m))) := by
  intro f g
  let U := scaler 4 hM
  let W := inputScale hM hq
  let x := annularPosition a R M q (W.symm f)
  let L : PhysOp 4 →L[ℂ] ℂ :=
    ((innerSL ℂ (U.symm g)).comp (diskPosition s M)).comp
      (ContinuousLinearMap.apply ℂ (PhysicalH 4) x)
  have he (H : PhysOp 4) :
      ⟪g,blockCoordinates hM hq (maskedBlock s a R M q H) f⟫ = L H := by
    rw [blockCoordinates_apply]
    change ⟪g,U (diskPosition s M (H x))⟫ = ⟪U.symm g,diskPosition s M (H x)⟫
    simpa only [U.apply_symm_apply] using U.inner_map_map (U.symm g) (diskPosition s M (H x))
  rw [he,hm.apply_block hε hM hq hq' hg hχ j L]
  apply integral_congr_ae
  filter_upwards with u
  have hw := paired_window ε s a (u.val.1/q) u.val.2 hM hq hR (W.symm f) (U.symm g)
  rw [mul_div_cancel₀ _ hq.ne'] at hw
  change lowWeight ε M j χ m u * ⟪U.symm g,diskPosition s M
    (globalShearFamily 4 ε (one_div_pos.mpr hM) u (annularPosition a R M q (W.symm f)))⟫ = _
  rw [hw,weightFactor]
  simp only [W,U,LinearIsometryEquiv.apply_symm_apply,mul_assoc]

#print axioms LowMask.weightFactor_bound
#print axioms LowMask.damped_block
end Flandrin.OpposingCutoff.Small
