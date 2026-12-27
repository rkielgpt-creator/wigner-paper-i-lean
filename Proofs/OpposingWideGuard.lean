module
public import OpposingWideGaussian
public import OpposingLowScalar
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open Real Set
open Flandrin.OpposingTemporal.Stationary.Low (power_smooth positive_ne shear_pos)
open scoped ContDiff

/-- A globally smooth map into the open right half-plane fixing Re z ≥ 1/4. -/
def safe (z : ℂ) := 1 + (Real.smoothTransition (4*z.re):ℂ)*(z-1)

theorem safe_smooth : ContDiff ℝ ∞ safe := by
  have hf := Complex.ofRealCLM.contDiff.comp (Real.smoothTransition.contDiff.comp
    (show ContDiff ℝ ∞ (fun z : ℂ => 4*z.re) from contDiff_const.mul Complex.reCLM.contDiff))
  exact contDiff_const.add (hf.mul (contDiff_id.sub contDiff_const))

theorem safe_eq {z : ℂ} (hz : 1/4 ≤ z.re) : safe z = z := by
  rw [safe,smoothTransition.one_of_one_le (by linarith),Complex.ofReal_one]
  ring

theorem safe_positive (z : ℂ) : 0 < (safe z).re := by
  by_cases hz : z.re ≤ 0
  · rw [safe,smoothTransition.zero_of_nonpos (by linarith),Complex.ofReal_zero,
      zero_mul,add_zero,Complex.one_re]
    exact one_pos
  rw [safe,Complex.add_re,Complex.one_re,Complex.mul_re,Complex.ofReal_im,zero_mul,sub_zero,
    Complex.ofReal_re,Complex.sub_re,Complex.one_re]
  have hp := mul_pos (smoothTransition.pos_of_pos (show 0 < 4*z.re by linarith)) (lt_of_not_ge hz)
  linarith only [hp,smoothTransition.le_one (4*z.re)]

theorem safe_ne (z : ℂ) : safe z ≠ 0 := positive_ne (safe_positive z)

theorem safe_power_smooth (j : ℕ) :
    ContDiff ℝ ∞ (fun z => safe z ^ ((j:ℂ)/2)) :=
  contDiff_iff_contDiffAt.mpr (fun z => power_smooth safe_smooth.contDiffAt (safe_positive z) j)

theorem center_smooth {b : ℝ} (hb : 1 ≤ b) : ContDiff ℝ ∞ (center b) := by
  have hb' := zero_lt_one.trans_le hb
  unfold center
  exact contDiff_const.mul ((contDiff_const.add (contDiff_const.mul
    (contDiff_id.pow 2))).sqrt (fun τ => (by positivity : 0 < 1+b*τ^2).ne'))

theorem scalar_guard {e σ τ t : ℝ} (hσ : 0 ≤ σ) (hτ : shearB e*τ^2 ≤ 1/16) (ht : 1 ≤ t) :
    safe (delta (shearB e) (frequency σ τ) t) = delta (shearB e) (frequency σ τ) t ∧
    safe (denominator e (frequency σ τ) t) = denominator e (frequency σ τ) t := by
  have hb := zero_lt_one.trans_le (shear_pos e)
  constructor
  · apply safe_eq
    rw [delta_re]
    linarith only [hτ,mul_nonneg (show 0 ≤ 1+shearB e by positivity) hσ,
      mul_nonneg hb.le (sq_nonneg σ),sq_nonneg t]
  · apply safe_eq
    rw [denominator_re]
    unfold shearB at hτ
    linarith only [hτ,sq_nonneg τ,mul_nonneg (sq_nonneg e) (sq_nonneg σ),
      pow_le_pow_left₀ (zero_le_one : (0:ℝ) ≤ 1) ht 2]

#print axioms safe_smooth
#print axioms safe_eq
#print axioms safe_positive
#print axioms safe_ne
#print axioms safe_power_smooth
#print axioms center_smooth
#print axioms scalar_guard
end Wigner.Opposing.Tube.Wide
