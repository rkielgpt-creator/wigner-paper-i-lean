module
public import FixedStep

@[expose] public section
noncomputable section
namespace Flandrin.FixedCount.Dirichlet
open MeasureTheory Set Real

def wave (s t : ℝ) : ℂ := Complex.exp (↑(s*t) * Complex.I) / t

theorem wave_pair (s t : ℝ) (ht : t ≠ 0) :
    wave s t + wave s (-t) = 2 * Complex.I * ↑(s * sinc (s*t)) := by
  by_cases h : s = 0
  · simp [wave,h]
  rw [sinc_of_ne_zero (mul_ne_zero h ht)]
  simp only [wave,mul_neg,Complex.ofReal_neg,Complex.exp_mul_I,
    Complex.sin_neg,Complex.cos_neg,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sin]
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast h
  field_simp
  ring

theorem wave_int {ε U : ℝ} (he : 0 < ε) (hu : ε ≤ U) (s : ℝ) :
    IntervalIntegrable (wave s) volume ε U ∧
    IntervalIntegrable (fun t => wave s (-t)) volume ε U := by
  have hn (x : ℝ) (hx : x ∈ uIcc ε U) : x ≠ 0 := by
    rw [uIcc_of_le hu] at hx
    exact (he.trans_le hx.1).ne'
  constructor
  · exact ContinuousOn.intervalIntegrable (by
      unfold wave
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx =>
        Complex.ofReal_ne_zero.mpr (hn x hx)))
  · exact ContinuousOn.intervalIntegrable (by
      unfold wave
      exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun x hx =>
        Complex.ofReal_ne_zero.mpr (neg_ne_zero.mpr (hn x hx))))

theorem wave_intervals {ε U : ℝ} (he : 0 < ε) (hu : ε ≤ U) (s : ℝ) :
    (∫ t in ε..U, wave s t) + (∫ t in -U..-ε, wave s t) =
      2 * Complex.I * ↑(integral (U*s)-integral (ε*s)) := by
  obtain ⟨h₁,h₂⟩ := wave_int he hu s
  rw [← intervalIntegral.integral_comp_neg,← intervalIntegral.integral_add h₁ h₂]
  have hw : (∫ t in ε..U, wave s t + wave s (-t)) =
      ∫ t in ε..U, 2 * Complex.I * ↑(s * sinc (s*t)) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hu] at hx
    exact wave_pair _ _ (he.trans_le hx.1).ne'
  rw [hw,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
    intervalIntegral.integral_const_mul]
  have hs := intervalIntegral.smul_integral_comp_mul_left sinc s (a:=ε) (b:=U)
  rw [smul_eq_mul,mul_comm s ε,mul_comm s U] at hs
  rw [hs]
  unfold integral
  rw [← intervalIntegral.integral_interval_sub_left
    (continuous_sinc.intervalIntegrable _ _) (continuous_sinc.intervalIntegrable _ _)]

#print axioms wave_intervals
end Flandrin.FixedCount.Dirichlet
