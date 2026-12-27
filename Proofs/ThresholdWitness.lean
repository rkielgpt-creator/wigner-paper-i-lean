module
public import ShearClock

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Complex Set Filter
noncomputable section
theorem positive_threshold_from_mean {s m:ℝ} (hs:0<s) (hm:0≤m) (F:ℝ→ℂ)
    (h:m < (∫R,F R ∂expMeasure s).re) :
 ∃R:ℝ,0<R ∧ m < (F R).re := by
  letI := isProbabilityMeasure_expMeasure hs
  have hn:(∫R,F R ∂expMeasure s)≠0 := by intro hz;rw [hz,Complex.zero_re] at h;linarith
  have hi := Integrable.of_integral_ne_zero hn
  have hay : ∀ᵐ R:ℝ ∂expMeasure s, 0<R := by
    rw [ae_iff]
    change expMeasure s {R:ℝ|¬0<R}=0
    have hz : (expMeasure s).real (Iic 0)=0 := by rw [←cdf_eq_real,cdf_expMeasure_eq hs];simp
    simpa only [not_lt, Set.Iic] using (measureReal_eq_zero_iff (μ:=expMeasure s) (s:=Iic 0)).mp hz
  by_contra! hf
  have hav : (∫R,(F R).re ∂expMeasure s)≤∫_ :ℝ,m ∂expMeasure s := by
    apply integral_mono_ae hi.re (integrable_const m)
    filter_upwards [hay] with R hR
    exact hf R hR
  rw [integral_const] at hav
  have hr: (∫ R, (F R).re ∂expMeasure s)=(∫R,F R ∂expMeasure s).re := integral_re hi
  rw [hr] at hav
  simpa using (not_lt.mpr (by simpa using hav) h)
#print axioms positive_threshold_from_mean
end
end Flandrin