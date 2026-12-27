module
public import OpposingExtPair

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

theorem exterior_block_pair {e M q : ℝ} {χ : ℝ → ℝ} {m : ℝ × ℝ → ℂ}
    (he : 0 < e) (hM : 0 < M) (hq : 0 < q) (hq' : q ≤ 1)
    (hm : LowMask (paperB e) q 1 m) (hχ : Continuous χ) (j : ℕ)
    (P Q : EnergyMask) (f g : PhysicalH 4) :
    ⟪g,(P.physical 4 (√M)).position (block 4 e (one_div_pos.mpr hM) M j χ m
      ((Q.physical 4 (q*√M)).position f))⟫ =
      ((M*q:ℝ):ℂ)^2 * ∫ p, ∫ Y, ∫ X,
        exteriorTest P Q (inputScale hM hq f) (scaler 4 hM g) (Y,X) *
          exteriorKernel e M q j χ m X Y p := by
  let L : PhysOp 4 →L[ℂ] ℂ :=
    ((innerSL ℂ g).comp (P.physical 4 (√M)).position).comp
      (ContinuousLinearMap.apply ℂ (PhysicalH 4) ((Q.physical 4 (q*√M)).position f))
  let H (p : ℝ × ℝ) := lowWeight e M j χ m p *
    L (globalShearFamily 4 e (one_div_pos.mpr hM) p)
  have h0 (p : ℝ × ℝ) (hp : p ∉ Function.support m) : H p = 0 := by
    simp [H,lowWeight,Function.notMem_support.mp hp]
  change L (block 4 e (one_div_pos.mpr hM) M j χ m) = _
  rw [hm.apply_block he hM hq hq' le_rfl hχ j L]
  change (∫ u : Function.support m, H u.val ∂maskMeasure m) = _
  rw [maskMeasure,integral_subtype_comap (measurableSet_support hm.measurable) H,
    setIntegral_eq_integral_of_forall_compl_eq_zero h0,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with p
  change lowWeight e M j χ m p * ⟪g,(P.physical 4 (√M)).position
    (globalShearFamily 4 e (one_div_pos.mpr hM) (p.1,p.2)
      ((Q.physical 4 (q*√M)).position f))⟫ = _
  rw [exterior_cartesian_pair hM hq]
  simp only [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Y
  apply integral_congr_ae
  filter_upwards with X
  unfold exteriorKernel
  ring

#print axioms exterior_block_pair
end Flandrin.OpposingShell
