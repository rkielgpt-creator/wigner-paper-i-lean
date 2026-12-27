module
public import WignerCenterAverageAstra
public import OpposingWindowReduction

@[expose] public section
noncomputable section
namespace Flandrin.OpposingCenter.Pure
open MeasureTheory Set Real InverseCutoff OpposingGlobal Wigner.Opposing.Tube

theorem physical_norm_from_unit {x : PhysicalH 4} {C : ℝ} (hc : 0 ≤ C)
    (h : ∀ g : PhysicalH 4, ‖g‖ = 1 → ‖inner ℂ g x‖ ≤ C) : ‖x‖ ≤ C := by
  by_cases hx : x = 0
  · simpa [hx] using hc
  have hx0 := norm_pos_iff.mpr hx
  have hu : ‖((‖x‖⁻¹:ℝ):ℂ) • x‖ = 1 := by
    rw [norm_smul,Complex.norm_real,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ hx0.ne']
  have he := h _ hu
  rw [inner_smul_left,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_of_nonneg (by positivity),← inner_self_re_eq_norm,inner_self_eq_norm_sq,
    pow_two,← mul_assoc,inv_mul_cancel₀ hx0.ne',one_mul] at he
  exact he

/-- The Jacobian σ is included. No amplitude derivatives enter the estimate. -/
theorem center_slice_op {σ u v C B : ℝ} (hσ : 0 < σ) (hC : 0 ≤ C)
    (A : ℝ → PhysOp 4) (ha : Continuous A)
    (hb : ∀ f g : PhysicalH 4, σ * (∫ τ in Icc u v, ‖inner ℂ g (A τ f)‖) ≤ C*(‖f‖^2+‖g‖^2))
    (m : ℝ → ℂ) (hm : Measurable m) (hB : 0 ≤ B) (hmb : ∀ τ ∈ Icc u v, ‖m τ‖ ≤ B) :
    σ * ‖∫ τ in Icc u v, m τ • A τ‖ ≤ B*(2*C) := by
  let μ := volume.restrict (Icc u v)
  let T := fun τ => m τ • A τ
  have hi : Integrable A μ := ha.continuousOn.integrableOn_compact isCompact_Icc
  have ht : Integrable T μ := by
    refine (hi.norm.const_mul B).mono' (hm.aestronglyMeasurable.smul hi.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    unfold T
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hmb τ hτ) (norm_nonneg _)
  rw [mul_comm σ,← le_div_iff₀ hσ]
  refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) ?_
  intro f hf
  refine physical_norm_from_unit (by positivity) ?_
  intro g hg
  have ht' : Integrable (fun τ => T τ f) μ :=
    (ContinuousLinearMap.apply ℂ (PhysicalH 4) f).integrable_comp ht
  have ha' : Integrable (fun τ => ‖inner ℂ g (A τ f)‖) μ := by
    have h : Continuous (fun τ => inner ℂ g (A τ f)) :=
      continuous_const.inner (ha.clm_apply continuous_const)
    exact h.norm.continuousOn.integrableOn_compact isCompact_Icc
  rw [ContinuousLinearMap.integral_apply ht,← integral_inner ht']
  refine (norm_integral_le_of_norm_le (ha'.const_mul B) ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    change ‖inner ℂ g (m τ • A τ f)‖ ≤ B * ‖inner ℂ g (A τ f)‖
    rw [inner_smul_right,norm_mul]
    exact mul_le_mul_of_nonneg_right (hmb τ hτ) (norm_nonneg _)
  · rw [integral_const_mul,le_div_iff₀ hσ,mul_assoc,mul_comm _ σ]
    refine mul_le_mul_of_nonneg_left ?_ hB
    simpa only [hf,hg,one_pow,show (1:ℝ)+1=2 by norm_num,mul_comm C] using hb f g

theorem center_family_cont (ε : ℝ) {σ : ℝ} (hσ : 0 < σ) (h : ℝ) :
    Continuous (fun τ => globalShearFamily 4 ε hσ (τ,time (shearB ε) σ τ h)) := by
  refine (globalShearFamily_continuous 4 ε hσ).comp ?_
  unfold time Wigner.Opposing.Tube.center
  fun_prop

theorem low_slice_op (ε L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ σ : ℝ, ∀ hσ : 0 < σ, ∀ h : ℝ, |h| ≤ L →
    ∀ m : ℝ → ℂ, Measurable m → ∀ B : ℝ, 0 ≤ B → (∀ τ ∈ Icc σ 1, ‖m τ‖ ≤ B) →
    σ * ‖∫ τ in Icc σ 1, m τ • globalShearFamily 4 ε hσ
        (τ,time (shearB ε) σ τ h)‖ ≤ B*C := by
  obtain ⟨C,hC,hb⟩ := physical_low_uniform ε L
  refine ⟨2*C, by positivity, ?_⟩
  intro σ hσ h hh m hm B hB hmb
  exact center_slice_op hσ hC _ (center_family_cont ε hσ h) (hb σ hσ h hh) m hm hB hmb

#print axioms physical_norm_from_unit
#print axioms center_slice_op
#print axioms center_family_cont
#print axioms low_slice_op
end Flandrin.OpposingCenter.Pure
