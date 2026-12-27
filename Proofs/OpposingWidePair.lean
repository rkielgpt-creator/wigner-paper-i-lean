module
public import OpposingWideRescale

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin Flandrin.OpposingGlobal Flandrin.OpposingCutoff.Small
open Flandrin.InverseCutoff Flandrin.OpposingGlobal.Swap
open scoped Real ComplexConjugate ComplexInnerProductSpace

theorem wide_operator_pair {e L R l c q K : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hR : 1 ≤ R) (hq : 0 < q) (hi : Integrable (retainedAction e R hR j χ) volume)
    (a b : ℝ) (f g : PhysicalH 4) :
    let H := retainedWideOp e L R l c q K hR j χ
    let P := ((annularMask a b).physical 4 (q*√R)).position
    let hR' := zero_lt_one.trans_le hR
    ⟪g,(H-H.comp P) f⟫ =
      ((R*q:ℝ):ℂ)^2 * ∫ p in retainedQuadrant, ∫ Y, ∫ X,
        wideTest a b (inputScale hR' hq f) (scaler 4 hR' g) (Y,X) *
        wideKernel e L R l c q K j χ X Y p := by
  intro H P hR'
  let F := f - P f
  let M := retainedWideBand e L R l c q K
  let A := retainedMasked (retainedAction e R hR j χ) M
  have hA : IntegrableOn A retainedQuadrant := (retained_integrable_mask hi
    (retained_wide_band_measurable _ _ _ _ _ _ _) (retained_wide_band_range _ _ _ _ _ _ _)).integrableOn
  have h₀ := (ContinuousLinearMap.apply ℂ (PhysicalH 4) F).integrable_comp hA
  change ⟪g,H f - H (P f)⟫ = _
  rw [←map_sub]
  change ⟪g,(∫ p in retainedQuadrant,A p) F⟫ = _
  rw [ContinuousLinearMap.integral_apply hA F,←integral_const_mul]
  refine ((innerSL ℂ g).integral_comp_comm h₀).symm.trans ?_
  apply setIntegral_congr_fun
  · exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_const measurable_snd)
  intro p hp
  change ⟪g,A p F⟫ = _
  have hsmul (x : ℂ) (B : PhysOp 4) (y : PhysicalH 4) : (x • B) y = x • B y := rfl
  have hshear (σ σ' : ℝ) (hs : 0 < σ) (hs' : 0 < σ') (h : σ = σ') :
      globalShearFamily 4 e hs = globalShearFamily 4 e hs' := by cases h; rfl
  unfold A F P M
  rw [retainedMasked,retainedAction,tubeWeightedAction,
    hshear R⁻¹ (1/R) _ (one_div_pos.mpr hR') (one_div R).symm,
    hsmul,hsmul,hsmul,inner_smul_right,inner_smul_right,inner_smul_right]
  rw [show p = (p.1,p.2) from rfl,wide_cartesian_pair hR' hq]
  simp only [tubeCoordinate,abs_of_pos hp.2,←integral_const_mul]
  apply integral_congr_ae
  filter_upwards with Y
  apply integral_congr_ae
  filter_upwards with X
  simp only [wideKernel,one_div]
  ring

#print axioms wide_operator_pair
end Wigner.Opposing.Tube
