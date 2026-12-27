module
public import ClockUnique
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter Complex
noncomputable section
/-- Corresponding genuine complex-kernel pointwise inversion by the two real
coordinate functionals, with all integrability discharged by uniform bounds. -/
theorem complex_clock_injective (f g:ℝ→ℂ) (hf:Continuous f) (hg:Continuous g)
    (B C:ℝ) (hB:∀t,‖f t‖≤B) (hC:∀t,‖g t‖≤C)
    (h:∀s:ℝ,0<s → (∫ t,f t∂expMeasure s)=(∫ t,g t∂expMeasure s))
    (R:ℝ) (hR:0<R) : f R=g R := by
  have hi (s:ℝ) (hs:0<s) : Integrable f (expMeasure s) ∧ Integrable g (expMeasure s) := by
    letI := isProbabilityMeasure_expMeasure hs
    exact ⟨(integrable_const B).mono' hf.aestronglyMeasurable (Eventually.of_forall hB),
      (integrable_const C).mono' hg.aestronglyMeasurable (Eventually.of_forall hC)⟩
  have hb (t:ℝ) : ‖f t-g t‖ ≤ B+C := (norm_sub_le _ _).trans (add_le_add (hB t) (hC t))
  apply Complex.ext
  · apply clock_injective (fun t=>(f t).re) (fun t=>(g t).re) (Complex.continuous_re.comp hf)
      (Complex.continuous_re.comp hg) (B+C) (fun t _=> (Complex.abs_re_le_norm (f t-g t)).trans (hb t)) _
      (fun s hs=>(hi s hs).1.re) (fun s hs=>(hi s hs).2.re) R hR
    intro s hs
    exact ((integral_re (hi s hs).1).trans (congrArg Complex.re (h s hs))).trans (integral_re (hi s hs).2).symm
  · apply clock_injective (fun t=>(f t).im) (fun t=>(g t).im) (Complex.continuous_im.comp hf)
      (Complex.continuous_im.comp hg) (B+C) (fun t _=> (Complex.abs_im_le_norm (f t-g t)).trans (hb t)) _
      (fun s hs=>(hi s hs).1.im) (fun s hs=>(hi s hs).2.im) R hR
    intro s hs
    exact ((integral_im (hi s hs).1).trans (congrArg Complex.im (h s hs))).trans (integral_im (hi s hs).2).symm
#print axioms complex_clock_injective
end
end Flandrin
