module
public import ShearKernelTail
public import InverseUncutAssemblyDot
@[expose] public section

/-! Absolute control away from both axes and the caustic. We keep the
real damping parameter throughout. The same constant works at every
positive damping and for any bounded multiplier supported here. -/
noncomputable section
namespace Flandrin.Shear
open Complex MeasureTheory
open scoped Real
variable {b σ ε δ : ℝ}

def tubeCenter (b τ : ℝ) := 2 * √(1 + b*τ^2)

theorem determinant_gap (hb : 0 < b) (hσ : 0 < σ) (τ t : ℝ) :
    |1+b*τ^2-t^2/4| ≤ D b (dampFreq σ τ) t := by
  apply (sq_le_sq₀ (abs_nonneg _) (D_pos hb (by simpa) _).le).mp
  rw [sq_abs, D_sq hb,normSq_apply,dampFreq_re,dampFreq_im]
  have h : 0 ≤ b*σ^2 * (2 + 2*b*τ^2 + t^2/2 + b*σ^2) := by positivity
  linarith only [h]

theorem outside_gap (hb : 0 < b) (hσ : 0 < σ) {τ t : ℝ}
    (h : δ ≤ abs (|t| - tubeCenter b τ)) :
    δ * (tubeCenter b τ + |t|) ≤ 4 * D b (dampFreq σ τ) t := by
  have hp : 0 ≤ tubeCenter b τ := by unfold tubeCenter; positivity
  have h2 : tubeCenter b τ ^2 = 4*(1 + b*τ^2) := by
    rw [tubeCenter,mul_pow,Real.sq_sqrt (by positivity)]
    ring
  calc
    _ ≤ abs (|t| - tubeCenter b τ) * (tubeCenter b τ + |t|) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = 4 * |1+b*τ^2-t^2/4| := by
      rw [abs_sub_comm,← abs_of_nonneg (add_nonneg hp (abs_nonneg t)),← abs_mul,mul_comm (_ - _) (_ + _),← sq_sub_sq,
        h2,sq_abs,show 4*(1+b*τ^2)-t^2 = 4*(1+b*τ^2-t^2/4) by ring, abs_mul,
        abs_of_pos (show (0:ℝ)<4 by norm_num)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (determinant_gap hb hσ τ t) (by norm_num)

theorem exterior_growth (hb : 1 ≤ b) (hε : 0 < ε) (hδ : 0 < δ) (hσ : 0 < σ)
    (x y : ℝ) (h : δ ≤ abs (|ε*(x-y)| - tubeCenter b (x+y))) :
    1+|x|+|y| ≤ (2+ε⁻¹)*(4/δ) *
      (D b (dampFreq σ (x+y)) (ε*(x-y)) + 2 * √b * σ) := by
  have hp := zero_lt_one.trans_le hb
  let T := tubeCenter b (x+y)
  have hT : 1 + |x+y| ≤ T := by
    unfold T tubeCenter
    have h1 : 1 ≤ √(1+b*(x+y)^2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      nlinarith [mul_nonneg hp.le (sq_nonneg (x+y))]
    have h2 : |x+y| ≤ √(1+b*(x+y)^2) := by
      rw [Real.le_sqrt (by positivity) (by positivity),sq_abs]
      nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg (x+y))]
    linarith
  have ht : |x-y| = ε⁻¹ * |ε*(x-y)| := by rw [abs_mul,abs_of_pos hε,inv_mul_cancel_left₀ hε.ne']
  have hx := abs_add_le (x+y) (x-y)
  have hy := abs_sub (x+y) (x-y)
  rw [show x+y+(x-y)=2*x by ring,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hx
  rw [show x+y-(x-y)=2*y by ring,abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at hy
  have hg := outside_gap hp hσ h
  calc
    _ ≤ (2+ε⁻¹)*(T+|ε*(x-y)|) := by
      have hn : 0 ≤ T := by linarith [abs_nonneg (x+y)]
      linarith only [hx,hy,ht,hT,hn,mul_nonneg (inv_nonneg.mpr hε.le) hn,abs_nonneg (ε*(x-y))]
    _ ≤ _ := by
      rw [mul_assoc (2+ε⁻¹)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [div_mul_eq_mul_div,le_div_iff₀ hδ]
      unfold T
      linarith only [hg,show 0 ≤ 2*√b*σ by positivity]

#print axioms exterior_growth
end Flandrin.Shear
