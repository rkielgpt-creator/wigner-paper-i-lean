module
public import OpposingInterior

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Set Wigner.Opposing.Tube Flandrin.InverseCutoff
open scoped Real ContDiff

theorem tube_masked_slice {ε σ R δ : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (m : ℝ × ℝ → ℂ) (hm : ∀ p, ‖m p‖ ≤ 1)
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχsupp : ∀ u, δ < |u| → χ u=0) (τ : ℝ) :
    ‖∫ t in Ioi (0:ℝ), m (τ,t) • tubeWeightedAction (globalShearFamily 4 ε hσ) ε σ R j χ (τ,t)‖ ≤
    fixedTubeWeightConstant ε σ R * ((3+2*shearB ε)^2 / σ^2) * (π / |σ⁻¹|) := by
  let W := fixedTubeWeightConstant ε σ R
  let L := (3+2*shearB ε)^2 / σ^2
  let c := Wigner.Opposing.Tube.center (shearB ε) τ
  let P := fun t : ℝ => (1+(σ⁻¹*(t-c))^2)⁻¹
  have hw : 0 ≤ W := fixedTubeWeightConstant_nonneg _ _ _
  have hl : 0 ≤ L := by unfold L; positivity
  have hp (t : ℝ) : 0 ≤ P t := by unfold P; positivity
  have hi : Integrable (fun t => W*L*P t) volume :=
    ((integrable_inv_one_add_mul_sq (inv_ne_zero hσ.ne')).comp_sub_right c).const_mul (W*L)
  refine le_trans (norm_integral_le_of_norm_le hi.restrict ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_smul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hm (τ,t))).trans ?_
    by_cases hc : absoluteTubeCond ε δ (τ,t)
    · have hwt : ‖tubeWeight ε σ τ t R j‖ ≤ W := by
        refine (weightedTube_linear_decay (R:=R) hσ hσ1 hδ hj (τ,t) hc).trans ?_
        exact mul_le_of_le_one_right hw (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (abs_nonneg τ)))
      have hOp : ‖globalShearFamily 4 ε hσ (τ,t)‖ ≤ L * P t :=
        shear_slice_pointwise hσ hσ1 (le_of_lt ht)
      rw [tubeWeightedAction,norm_smul,norm_smul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (hχ _).1]
      refine (mul_le_of_le_one_left (by positivity) (hχ _).2).trans ?_
      rw [mul_assoc W L]
      exact mul_le_mul hwt hOp (norm_nonneg _) hw
    · rw [tubeWeightedAction,hχsupp _ (lt_of_not_ge hc),Complex.ofReal_zero,norm_smul,norm_zero,zero_mul]
      exact mul_nonneg (mul_nonneg hw hl) (hp t)
  · refine (setIntegral_le_integral hi (Filter.Eventually.of_forall
      (fun t => mul_nonneg (mul_nonneg hw hl) (hp t)))).trans_eq ?_
    rw [integral_const_mul]
    congr 1
    exact (integral_sub_right_eq_self (fun x : ℝ => (1+(σ⁻¹*x)^2)⁻¹) c).trans
      (integral_univ_inv_one_add_mul_sq _)

/-- The unscaled positive frequency integral over the first temporal strip.
The constant is independent of the level R, cutoff profile and spectator count. -/
theorem short_mask_uniform {ε R δ : ℝ} {j : ℕ} (χ : ℝ → ℝ)
    (m : ℝ × ℝ → ℂ) (hm : ∀ p, ‖m p‖ ≤ 1)
    (hc : Measurable m) (hε : 0 < ε) (hR : 1 ≤ R) (hδ : δ ≤ 1/(16*shearB ε))
    (hj : j ≤ 2) (hχc : Continuous χ) (hχ : ∀ u, 0 ≤ χ u ∧ χ u ≤ 1)
    (hχsupp : ∀ u, δ < |u| → χ u=0) :
    ‖∫ p in (Ioc (0:ℝ) (2*R⁻¹)) ×ˢ Ioi (0:ℝ),
        m p • tubeWeightedAction (globalShearFamily 4 ε (inv_pos.mpr (zero_lt_one.trans_le hR)))
          ε R⁻¹ R j χ p‖ ≤
      2 * fixedTubeWeightConstant ε 1 1 * (3 + 2 * shearB ε)^2 * π := by
  have hR0 := zero_lt_one.trans_le hR
  have hs := inv_pos.mpr hR0
  have hs1 := inv_le_one_of_one_le₀ hR
  have hi := weightedPhysicalTube_integrable_four (R:=R) χ hε hs hs1 hδ hj hχc hχ hχsupp
  have hi' : Integrable (fun p => m p • tubeWeightedAction
      (globalShearFamily 4 ε hs) ε R⁻¹ R j χ p) volume := by
    refine hi.norm.mono' (hc.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall (fun p => by
      rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) (hm p))
  rw [Measure.volume_eq_prod] at hi' ⊢
  rw [setIntegral_prod _ hi'.integrableOn]
  let B := fixedTubeWeightConstant ε R⁻¹ R * ((3+2*shearB ε)^2/(R⁻¹)^2) * (π/|(R⁻¹)⁻¹|)
  refine (norm_integral_le_of_norm_le (integrable_const B)
    (Filter.Eventually.of_forall (fun τ => tube_masked_slice χ m hm hs hs1 hδ hj hχ hχsupp τ))).trans_eq ?_
  rw [setIntegral_const,Measure.real,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul]
  unfold B fixedTubeWeightConstant
  rw [inv_mul_cancel₀ hR0.ne',one_mul,inv_inv,abs_of_pos hR0]
  field_simp

#print axioms tube_masked_slice
#print axioms short_mask_uniform
end Flandrin.OpposingGlobal
