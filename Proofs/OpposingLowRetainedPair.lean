module
public import OpposingLowMaskedEnergy

@[expose] public section

/-! The exact temporal integral of the physical retained block on any
pair of projected angular tensors. The time mask is allowed to be merely
measurable. No estimates on derivatives of that mask are used. -/
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingTemporal.Stationary.Low
open Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap Flandrin.InverseCutoff
open Flandrin.OpposingShell Wigner.PaperOneTrapasso
open Flandrin.OpposingCutoff.Small (Four EnergyMask annularMask diskMask retainedBlock
  LowMask maskMeasure lowWeight)
open scoped InnerProductSpace Topology Real

variable {e M q d K : ℝ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}

def retainedLowPair (e M q s T K : ℝ) (j : ℕ) (χ : ℝ → ℝ) (m : ℝ × ℝ → ℂ)
    (ℓ : ℕ) (v f : ℝ → ℂ) : ℂ :=
  ∫ p : Function.support m, lowWeight e M j χ m p *
    retainedScalarPair (shearB e) (1/M) p.val.1 p.val.2 K
      (retainedEnergyMask (annularMask s T) (diskMask T) (√M) (q*√M)) ℓ
        (retainedRescale K v) (retainedRescale K f) ∂maskMeasure m

theorem retained_low_pair (hm : LowMask (paperB e) q d m)
    (he : 0 < e) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1) (hd : d ≤ 1)
    (hK : 0 < K) (hχ : Continuous χ) (s T : ℝ) (j ℓ : ℕ) (h g : TubeAngularL2)
    (v f : Data ℝ) :
    ⟪retainedPhysicalTensor h v,retainedBlock s T M q
      (block 4 e (one_div_pos.mpr hM) M j χ m)
        (retainedPhysicalTensor (angularZonalProj ℓ g) f)⟫_ℂ =
    retainedLowPair e M q s T K j χ m ℓ v f * ⟪h,angularZonalProj ℓ g⟫_ℂ := by
  let P := ((annularMask s T).physical 4 (√M)).position
  let Q := ((diskMask T).physical 4 (q*√M)).position
  let x := Q (retainedPhysicalTensor (angularZonalProj ℓ g) f)
  let L : PhysOp 4 →L[ℂ] ℂ :=
    ((innerSL ℂ (retainedPhysicalTensor h v)).comp P).comp
      (ContinuousLinearMap.apply ℂ (PhysicalH 4) x)
  change L (block 4 e (one_div_pos.mpr hM) M j χ m) = _
  rw [hm.apply_block he hM hq hq' hd hχ j L,retainedLowPair,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  rw [mul_assoc]
  exact congrArg (lowWeight e M j χ m u * ·)
    (retained_masked_pair (one_div_pos.mpr hM) hK e u.val.1 u.val.2 (annularMask s T)
      (diskMask T) (√M) (q*√M) ℓ h g v f)

end Wigner.Opposing.Tube
