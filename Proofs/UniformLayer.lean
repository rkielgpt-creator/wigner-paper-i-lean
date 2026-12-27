module
public import CutClock

@[expose] public section
namespace Flandrin
open Set MeasureTheory Filter
noncomputable section
theorem cutoff_uniform_survival (A q:ℝ) (hq:0≤q) :
    (∫ t in Icc 0 A, (if q≤t then 1 else 0:ℝ))=max (A-q) 0 := by
  change (∫ t, (Ici q).indicator (fun _=>1:ℝ→ℝ) t ∂volume.restrict (Icc 0 A))=_
  rw [integral_indicator measurableSet_Ici,Measure.restrict_restrict measurableSet_Ici]
  have h : Ici q ∩ Icc 0 A = Icc q A := by ext x; simp only [mem_inter_iff,mem_Ici,mem_Icc]; constructor <;> intro H <;> exact ⟨H.1,by grind⟩
  rw [h,setIntegral_const,Real.volume_real_Icc]; simp
theorem cutoff_uniform_layer {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (Q : Ω → ℝ) (hQ : Measurable Q) (hQpos : ∀ᵐ x ∂μ, 0≤Q x)
    (W : Ω → ℝ) (hW : Integrable W μ) (A:ℝ) :
    (∫ t in Icc 0 A, (∫ x in {x | Q x ≤ t}, W x ∂μ)) =
      ∫ x, max (A-Q x) 0 * W x ∂μ := by
  let ν:Measure ℝ:=volume.restrict (Icc 0 A)
  letI : IsFiniteMeasure ν := ⟨by change (volume.restrict (Icc 0 A)) univ<⊤; simp [Real.volume_Icc]⟩
  have hi : Integrable (Function.uncurry fun t x => if Q x≤t then W x else 0) (ν.prod μ) :=
    (hW.comp_snd ν).indicator (measurableSet_le (hQ.comp measurable_snd) measurable_fst)
  have hc (t:ℝ) : (∫ x in {x | Q x≤t}, W x ∂μ) =
      ∫ x,(if Q x≤t then W x else 0) ∂μ := (integral_indicator (measurableSet_le hQ measurable_const)).symm
  change (∫t,(∫x in {x|Q x≤t},W x ∂μ) ∂ν)=_
  simp_rw [hc]
  rw [integral_integral_swap hi]
  refine integral_congr_ae ?_
  filter_upwards [hQpos] with x hx
  simp_rw [show ∀t:ℝ,(if Q x≤t then W x else 0)=(if Q x≤t then (1:ℝ) else 0)*W x by intro t; split <;> simp]
  rw [integral_mul_const,show (∫t, (if Q x≤t then (1:ℝ) else 0) ∂ν)=max (A-Q x) 0 from cutoff_uniform_survival _ _ hx]
#print axioms cutoff_uniform_layer
end
end Flandrin