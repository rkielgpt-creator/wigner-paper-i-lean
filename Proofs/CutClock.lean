module
public import ModeCDF
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace Flandrin
open Set MeasureTheory ProbabilityTheory Filter
noncomputable section
/-- Abstract form of taking a positive independent threshold. In particular it
is valid for the *complex* Wigner cross kernel on all the phase coordinates,
not just for a signed real mode. Integrability and threshold measurability are
explicit; there is no silent Fubini step. -/
theorem cutoff_clock {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
    (Q : Ω → ℝ) (hQ : Measurable Q) (hQpos : ∀ᵐ x ∂μ, 0≤Q x)
    (W : Ω → ℂ) (hW : Integrable W μ) (s : ℝ) (hs : 0<s) :
    (∫ t, (∫ x in {x | Q x ≤ t}, W x ∂μ) ∂expMeasure s) =
      ∫ x, (Real.exp (-(s*Q x)):ℂ)*W x ∂μ := by
  letI := isProbabilityMeasure_expMeasure hs
  have hi : Integrable (Function.uncurry fun t x => if Q x≤t then W x else 0)
      ((expMeasure s).prod μ) :=
    (hW.comp_snd (expMeasure s)).indicator (measurableSet_le (hQ.comp measurable_snd) measurable_fst)
  have hc (t:ℝ) : (∫ x in {x | Q x≤t}, W x ∂μ) =
      ∫ x,(if Q x≤t then W x else 0) ∂μ := (integral_indicator (measurableSet_le hQ measurable_const)).symm
  simp_rw [hc]
  rw [integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards [hQpos] with x hx
  simp_rw [show ∀t:ℝ,(if Q x≤t then W x else 0) =
    (if Q x≤t then (1:ℝ) else 0) • W x by intro t; split <;> simp]
  rw [integral_smul_const,exp_survival s (Q x) hs hx,Complex.real_smul]
#print axioms cutoff_clock
end
end Flandrin
