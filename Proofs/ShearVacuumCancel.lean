module
public import ShearVacuumOscillation
@[expose] public section
noncomputable section
namespace Wigner.SupplementPV
open MeasureTheory Complex Set Filter
open scoped ContDiff
variable {ψ : ℝ → ℂ} {P : ℝ}

structure CancellingBump (ψ : ℝ → ℂ) (P : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ ψ
  support : Window ψ
  bound : ∀ t, ‖ψ t‖ ≤ P
  second : ∀ t, ‖deriv (deriv ψ) t‖ ≤ P
  cancel : (∫ t, ψ t) = 0

theorem CancellingBump.nonneg (h : CancellingBump ψ P) : 0 ≤ P :=
  (norm_nonneg _).trans (h.bound 0)

theorem CancellingBump.small (h : CancellingBump ψ P) (z : ℝ) :
    ‖bumpIntegral ψ z‖ ≤ 8*P*|z| := by
  have hi : Integrable (fun t => ψ t * shiftCharacterDot z t) volume := h.support.int_mul h.smooth.continuous
    (continuous_iff_continuousAt.mpr fun t => (char_hasDeriv z t).continuousAt)
  have hj : Integrable ψ volume := by
    simpa only [mul_one] using h.support.int_mul (f:=(1:ℝ → ℂ)) h.smooth.continuous (continuous_const (y:=(1:ℂ)))
  have he : bumpIntegral ψ z = ∫ t, ψ t * (shiftCharacterDot z t-1) := by
    simp_rw [mul_sub,mul_one]
    rw [integral_sub hi hj,h.cancel,sub_zero]
    rfl
  rw [he,show 8*P*|z| = 4*(P*(|z| * 2)) by ring]
  apply window_bound
  · intro t
    by_cases ht : t ∈ Icc (-2:ℝ) 2
    · have hc : ‖shiftCharacterDot z t - 1‖ ≤ |z| * |t| := by
        rw [shiftCharacterDot,mul_comm _ I,← abs_mul,← Real.norm_eq_abs]
        exact Real.norm_exp_I_mul_ofReal_sub_one_le
      rw [norm_mul]
      exact mul_le_mul (h.bound t) (hc.trans (mul_le_mul_of_nonneg_left (abs_le.mpr ht)
        (abs_nonneg _))) (norm_nonneg _) h.nonneg
    · simp only [h.support t ht,zero_mul,norm_zero]
      exact mul_nonneg h.nonneg (by positivity)
  · intro t ht
    simp only [h.support t ht,zero_mul]

theorem CancellingBump.large (h : CancellingBump ψ P) {z : ℝ} (hz : z ≠ 0) :
    ‖bumpIntegral ψ z‖ ≤ 4*P*(|z|^2)⁻¹ := by
  have hi := bump_parts h.support h.smooth z
  have hj := bump_parts h.support.derivative ((contDiff_infty_iff_deriv.mp h.smooth).2) z
  have he : ((z:ℂ)*I)^2*bumpIntegral ψ z = bumpIntegral (deriv (deriv ψ)) z := by
    rw [pow_two,mul_assoc,hi,mul_neg,hj,neg_neg]
  have hb : ‖bumpIntegral (deriv (deriv ψ)) z‖ ≤ 4*P := by
    apply window_bound
    · intro t
      rw [norm_mul,shiftCharacter_norm_dot,mul_one]
      exact h.second t
    · intro t ht
      simp only [h.support.derivative.derivative t ht,zero_mul]
  rw [← he,norm_mul,norm_pow,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs] at hb
  rw [← div_eq_mul_inv,le_div_iff₀' (by positivity)]
  exact hb

def scaleMajor (s : ℝ) := min |s| (|s|^2)⁻¹

theorem CancellingBump.estimate (h : CancellingBump ψ P) (z : ℝ) :
    ‖bumpIntegral ψ z‖ ≤ 8*P*scaleMajor z := by
  have hp := h.nonneg
  by_cases hz : z = 0
  · simpa [hz,scaleMajor] using h.small z
  rw [scaleMajor,mul_min_of_nonneg _ _ (by positivity : 0 ≤ 8*P)]
  exact le_min (h.small z) ((h.large hz).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity)))

#print axioms CancellingBump.estimate
end Wigner.SupplementPV
