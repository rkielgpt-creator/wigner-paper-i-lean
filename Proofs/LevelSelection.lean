module
public import LocalizedLayer

@[expose] public section
namespace Flandrin
open Set MeasureTheory Filter
noncomputable section
theorem cutoff_mean_integrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SigmaFinite μ]
 (Q:Ω→ℝ) (hQ:Measurable Q) (W:Ω→ℝ) (hW:Integrable W μ) (A B:ℝ) :
 IntegrableOn (fun r=>∫x in {x|Q x≤r},W x ∂μ) (Icc A B) := by
  let ν:Measure ℝ:=volume.restrict (Icc A B)
  letI:IsFiniteMeasure ν:=⟨by change (volume.restrict (Icc A B)) univ<⊤;simp [Real.volume_Icc]⟩
  have hi:Integrable (Function.uncurry fun t x=>if Q x≤t then W x else 0) (ν.prod μ):=
    (hW.comp_snd ν).indicator (measurableSet_le (hQ.comp measurable_snd) measurable_fst)
  have hc(t:ℝ): (∫x in {x|Q x≤t},W x ∂μ)=∫x,(if Q x≤t then W x else 0) ∂μ:=
    (integral_indicator (measurableSet_le hQ measurable_const)).symm
  change Integrable (fun t=>∫x in {x|Q x≤t},W x ∂μ) ν
  simp_rw [hc];exact hi.integral_prod_left
theorem positive_level_of_local_gain {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SigmaFinite μ]
 (Q F:Ω→ℝ) (hQ:Measurable Q) (hF:Measurable F) (W:Ω→ℝ) (hW:Integrable W μ) (A B m:ℝ) (hAB:A≤B)
 (hwin:∀x,F x=Q x ∨ (A≤F x ∧ F x≤B ∧ A≤Q x ∧ Q x≤B))
 (base:∀r∈Icc A B,-1≤∫x in {x|Q x≤r},W x ∂μ)
 (gain:(m+1)*(B-A)<∫x,(Q x-F x)*W x ∂μ):
 ∃r∈Icc A B, m<∫x in {x|F x≤r},W x ∂μ := by
  have H:=localized_layer_gain μ Q F hQ hF W hW A B hwin
  by_contra! h
  have hi:=cutoff_mean_integrable μ Q hQ W hW A B
  have hj:=cutoff_mean_integrable μ F hF W hW A B
  letI:IsFiniteMeasure ((volume:Measure ℝ).restrict (Icc A B)):=⟨by simp [Real.volume_Icc]⟩
  have low:(∫_r in Icc A B,(-1:ℝ))≤∫r in Icc A B,(∫x in {x|Q x≤r},W x ∂μ) :=
    integral_mono_ae (integrable_const _) hi (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with r hr;exact base r hr)
  have high:(∫r in Icc A B,(∫x in {x|F x≤r},W x ∂μ))≤∫_r in Icc A B,m :=
    integral_mono_ae hj (integrable_const _) (by filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Icc] with r hr;exact h r hr)
  simp only [setIntegral_const,Real.volume_real_Icc,smul_eq_mul,max_eq_left (sub_nonneg.mpr hAB)] at low high
  nlinarith
#print axioms positive_level_of_local_gain
end
end Flandrin