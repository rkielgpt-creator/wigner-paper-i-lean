module
public import LapUnique
public import ExpVector
public import Mathlib.MeasureTheory.Measure.OpenPos

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
/-- A bounded continuous real response is determined pointwise on the open
positive axis by the genuine exponential-clock averages (not a formal transform). -/
theorem clock_injective (f g:ℝ→ℝ) (hf:Continuous f) (hg:Continuous g) (M:ℝ)
    (hB:∀t,0≤t → |f t-g t|≤M) (h:∀s:ℝ,0<s →
      (∫ t,f t∂expMeasure s)=(∫ t,g t∂expMeasure s))
    (hfi:∀s:ℝ,0<s → Integrable f (expMeasure s)) (hgi:∀s:ℝ,0<s → Integrable g (expMeasure s)) :
    ∀t,0<t → f t=g t := by
  let A (t:ℝ) := f t-g t
  have hA : Continuous A := hf.sub hg
  have hp : ∀ᵐ t ∂posAxis, 0<t := ae_restrict_mem measurableSet_Ioi
  have hweight : Integrable (fun t=> Real.exp (-t)) posAxis := by
    change IntegrableOn (fun t:ℝ=>Real.exp (-t)) (Ioi (0:ℝ)) (volume:Measure ℝ)
    simpa only [neg_one_mul] using (integrableOn_exp_mul_Ioi (a:=(-1:ℝ)) (by norm_num) 0)
  have hi : Integrable (fun t=>Real.exp (-t)*A t) posAxis := by
    apply (hweight.mul_const M).mono' ((Real.continuous_exp.comp continuous_neg).mul hA).aestronglyMeasurable
    filter_upwards [hp] with t ht
    change |Real.exp (-t) * A t| ≤ Real.exp (-t)*M
    rw [abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hB t ht.le) (Real.exp_nonneg _)
  have hm (n:ℕ) : (∫ t,Real.exp (-(((n:ℝ)+1)*t))*A t ∂posAxis)=0 := by
    let s:ℝ := n+1
    have hs : 0<s := by dsimp [s]; positivity
    have hz : (∫ t,A t ∂expMeasure s)=0 := by
      unfold A
      rw [integral_sub (hfi s hs) (hgi s hs),h s hs,sub_self]
    rw [expLaw_avg _ hs] at hz
    unfold clockAvg at hz
    simp_rw [mul_assoc,integral_const_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left hs.ne'
  have hAE := laplace_integer_ae hi hm
  have H : f =ᵐ[volume.restrict (Ioi (0:ℝ))] g := hAE.mono (fun _ ht=>sub_eq_zero.mp ht)
  exact fun t ht => Measure.eqOn_open_of_ae_eq H isOpen_Ioi hf.continuousOn hg.continuousOn ht
#print axioms clock_injective
end
end Flandrin
