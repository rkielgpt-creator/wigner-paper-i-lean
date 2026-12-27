module
public import OpposingRetainedPairing

@[expose] public section

/-! Q insertion on a whole physical low block. The parameter measure
is restricted by the actual mask. Its q² factor cancels the q⁻²
kernel prefactor before the geometric sum over q. -/
noncomputable section
namespace Flandrin.OpposingCutoff.Small
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped SchwartzMap

variable {ε δ μ A s T a R M q γ₀ d u v : ℝ} {j : ℕ} {χ : ℝ → ℝ}

theorem blockCoordinates_norm (hM : 0 < M) (hq : 0 < q) (Y : PhysOp 4) :
    ‖blockCoordinates hM hq Y‖ = ‖Y‖ := by
  let U := scaler 4 hM
  let W := inputScale hM hq
  change ‖(U : PhysicalH 4 →L[ℂ] Space Four).comp
    (Y.comp (W.symm : Space Four →L[ℂ] PhysicalH 4))‖ = ‖Y‖
  rw [ContinuousLinearMap.opNorm_linearIsometryEquiv_comp,
    ContinuousLinearMap.opNorm_comp_linearIsometryEquiv]

theorem outputDefect_norm (hM : 0 < M) (hq : 0 < q) (ε u v : ℝ) (Y : PhysOp 4) :
    ‖Y - (outputProjection ε M q u v).comp Y‖ =
      ‖(outputDefect hM ε q u v).comp (blockCoordinates hM hq Y)‖ := by
  rw [← blockCoordinates_norm hM hq]
  apply congrArg norm
  apply ContinuousLinearMap.ext
  intro f
  let x := Y ((inputScale hM hq).symm f)
  let P := outputProjection ε M q u v
  let U := scaler 4 hM
  change U (x-P x) = U x - U (P (U.symm (U x)))
  rw [map_sub,U.symm_apply_apply]

theorem retained_shell_error (w : LowWindow (paperB ε) δ μ A a R)
    (hw : OutputWindow ε s T δ A d u v) (hγ : γ₀ ≤ d)
    (hε : 0 < ε) (hj : j ≤ 2) (hχ : Continuous χ)
    (hs : tsupport χ ⊆ Icc (-(1/(16*shearB ε))) (1/(16*shearB ε))) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ M : ℝ, ∀ hM : 0 < M, 1 ≤ M →
      ∀ q : ℝ, 0 < q → q ≤ d → ∀ n : ℕ, (2:ℝ)^n ≤ M*q →
      ∀ m : ℝ × ℝ → ℂ, LowMask (paperB ε) q γ₀ m →
      let Y := retainedBlock s T M q (block 4 ε (one_div_pos.mpr hM) M j χ m)
      ‖Y - (outputProjection ε M q u v).comp Y‖ ≤ D * (1/2:ℝ)^n := by
  let b := EuclideanSpace.basisFun (Fin 4) ℝ
  obtain ⟨J,hJ,hjet⟩ := retained_jet w s hw.large b 3
  obtain ⟨C,hC,hbound⟩ := lowWeight_bound hj hχ hs
  have hA := zero_le_one.trans w.initial.one
  have hk := cost_nonneg b hA 3 (outputProfile u ε hw.outer)
  have hW := windowNorm_nonneg (V:=Four) (2*T)
  have hb := paperB_pos ε
  let P := C * cost b A 3 (outputProfile u ε hw.outer) * J * windowNorm Four (2*T)
  have hP : 0 ≤ P := by unfold P; positivity
  refine ⟨P * (180*paperB ε),by positivity,?_⟩
  intro M hM hM₁ q hq hq' n hL m hm Y
  have hd := hw.within.trans w.initial.band.small
  have hq₁ := hq'.trans hd
  have hg₁ := hγ.trans hd
  have hL₁ := (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)).trans hL
  have : IsFiniteMeasure (maskMeasure m) := hm.finite hb hq hq₁ hg₁
  have hz (p : Function.support m) : p.val.1/q ∈ times := (hm.band p.val p.property).1
  have hg (p : Function.support m) :
      |gamma (paperB ε) (q*(p.val.1/q)) p.val.2| ≤ d := by
    rw [mul_div_cancel₀ _ hq.ne']
    exact (hm.band p.val p.property).2.2.trans hγ
  let H (p : Function.support m) (y : Four) :=
    retainedFamily s hw.large (cartKeys (paperB ε) M q (p.val.1/q) p.val.2,y)
  have he (p : Function.support m) :
      ‖weightFactor ε M q j χ m p‖ ≤ C*(q^2)⁻¹*(M*q)^2 := by
    simpa only [pow_zero,mul_one] using hm.weightFactor_bound hM hq hC (hbound M hM₁ m hm.bound) p
  have hblock := hm.retained_block hε hM hq hq₁ hg₁ hχ j s hw.large
  have hest := hw.defect (H:=H) (b:=b) hM hq hq' hL₁ hblock hA
    (by positivity : 0 ≤ C*(q^2)⁻¹) hJ hz (fun p => (hm.band p.val p.property).2.1)
    hg he (fun _ _ _ _ => rfl) (fun _ _ _ => retained_support hw.small hw.large _)
    (fun p => hjet M q _ _ hM hq hL₁ (hq'.trans hw.within) (hz p) ((hg p).trans hw.within))
  rw [outputDefect_norm hM hq]
  have hv := hm.area hb hq hq₁ hg₁
  refine hest.trans (mul_le_mul ?_ (cubic_gain hL) (by positivity) (by positivity))
  calc
    _ = P * ((q^2)⁻¹ * (maskMeasure m).real univ) := by unfold P; ring
    _ ≤ P * ((q^2)⁻¹ * ((180*paperB ε)*q^2)) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (by positivity)) hP
    _ = _ := by rw [mul_comm (180*paperB ε),inv_mul_cancel_left₀ (by positivity)]

end Flandrin.OpposingCutoff.Small
