module
public import UniformLayer

@[expose] public section
namespace Flandrin
open Set MeasureTheory Filter
noncomputable section
def layerWeight (A B s : ℝ):ℝ:=max (B-max A s) 0
theorem interval_survival (A B s:ℝ) :
 (∫r in Icc A B, (if s≤r then 1 else 0:ℝ))=layerWeight A B s := by
  change (∫r,(Ici s).indicator (fun _=>1:ℝ→ℝ) r ∂volume.restrict (Icc A B))=_
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have h : Ici s ∩ Icc A B=Icc (max A s) B := by ext r;simp [and_comm,and_left_comm,and_assoc]
  rw [h,setIntegral_const,Real.volume_real_Icc]
  simp [layerWeight]
theorem interval_layer {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SigmaFinite μ]
 (Q:Ω→ℝ) (hQ:Measurable Q) (W:Ω→ℝ) (hW:Integrable W μ) (A B:ℝ) :
 (∫r in Icc A B, (∫ x in {x | Q x≤r}, W x ∂μ))=
 ∫x,layerWeight A B (Q x)*W x ∂μ := by
  let ν:Measure ℝ:=volume.restrict (Icc A B)
  letI:IsFiniteMeasure ν:=⟨by change (volume.restrict (Icc A B)) univ<⊤;simp [Real.volume_Icc]⟩
  have hi:Integrable (Function.uncurry fun t x=>if Q x≤t then W x else 0) (ν.prod μ):=
    (hW.comp_snd ν).indicator (measurableSet_le (hQ.comp measurable_snd) measurable_fst)
  have hc(t:ℝ): (∫x in {x|Q x≤t},W x ∂μ)=∫x,(if Q x≤t then W x else 0) ∂μ:=
    (integral_indicator (measurableSet_le hQ measurable_const)).symm
  change (∫t,(∫x in {x|Q x≤t},W x ∂μ) ∂ν)=_
  simp_rw [hc]
  rw [integral_integral_swap hi]
  apply integral_congr_ae;filter_upwards with x
  simp_rw [show ∀t:ℝ,(if Q x≤t then W x else 0)=(if Q x≤t then (1:ℝ) else 0)*W x by intro t;split <;> simp]
  rw [integral_mul_const,show (∫t,(if Q x≤t then (1:ℝ) else 0) ∂ν)=layerWeight A B (Q x) from interval_survival _ _ _]
theorem weight_integrable {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
 (Q:Ω→ℝ) (hQ:Measurable Q) (W:Ω→ℝ) (hW:Integrable W μ) (A B:ℝ) :
 Integrable (fun x=>layerWeight A B (Q x)*W x) μ := by
  have hm:Measurable (fun x=>layerWeight A B (Q x)) :=
    (measurable_const.sub (measurable_const.max hQ)).max measurable_const
  have hb:∀x,‖layerWeight A B (Q x)‖≤max (B-A) 0 := by
    intro x;unfold layerWeight;rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le_max_right _ (sub_le_sub_left (le_max_left A (Q x)) B)
  exact hW.bdd_mul hm.aestronglyMeasurable (ae_of_all μ hb)
theorem localized_layer_gain {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [SigmaFinite μ]
 (Q F:Ω→ℝ) (hQ:Measurable Q) (hF:Measurable F) (W:Ω→ℝ) (hW:Integrable W μ) (A B:ℝ)
 (hwin:∀x,F x=Q x ∨ (A≤F x ∧ F x≤B ∧ A≤Q x ∧ Q x≤B)) :
 (∫r in Icc A B, (∫ x in {x | F x≤r}, W x ∂μ))-
 (∫r in Icc A B, (∫ x in {x | Q x≤r}, W x ∂μ)) =
 ∫x,(Q x-F x)*W x ∂μ := by
  rw [interval_layer μ F hF W hW,interval_layer μ Q hQ W hW,
    ←integral_sub (weight_integrable μ F hF W hW A B) (weight_integrable μ Q hQ W hW A B)]
  apply integral_congr_ae;filter_upwards with x
  rcases hwin x with h|⟨h1,h2,h3,h4⟩
  · simp [h]
  · simp only [layerWeight,max_eq_right h1,max_eq_right h3,max_eq_left (sub_nonneg.mpr h2),max_eq_left (sub_nonneg.mpr h4)]
    ring
#print axioms localized_layer_gain
end
end Flandrin