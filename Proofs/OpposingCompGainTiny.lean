module
public import OpposingCompGainRatio

@[expose] public section

/-! The shell index can be chosen separately in each part of the
low sum. The harmonic gain is summed over κ after this index. -/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace
variable {a b c d C M e a₁ c₁ L c₀ : ℝ} {j ℓ : ℕ}
variable {G : Params → ℕ → ℝ → ℝ → ℂ} {p : Params} {H : VAmplitude} {χ ψ ψE : ℝ → ℝ}

variable {J : Finset Triple} {I : Finset ℤ} {w : ℕ} {D E : ℝ}


theorem gain_le_kappa {n κ : ℝ} (hn : 1 ≤ n) (hk : 0 < κ) : gain n κ ≤ κ := by
  rw [gain]
  split
  · exact div_le_self hk.le hn
  next h =>
    have hx : n / κ ≤ 1 := (div_le_one hk).mpr (le_of_not_ge h)
    have hy := sqrt_le_sqrt (sqrt_le_sqrt hx)
    rw [sqrt_one,sqrt_one] at hy
    exact hy.trans (hn.trans (le_of_not_ge h))

theorem gain_interpolate {n κ z : ℝ} (hn : 1 ≤ n) (hk : 0 < κ) (hz : 0 ≤ z) :
    min (gain n κ) (z/κ) ≤ √(gain n κ) * √(√z) := by
  have hg := gain_nonneg (zero_lt_one.trans_le hn) hk
  let X := min (gain n κ) (z/κ)
  have hx : 0 ≤ X := le_min hg (by positivity)
  have hx' : X ≤ √z := by
    apply (Real.le_sqrt hx hz).mpr
    rw [sq]
    exact (mul_le_mul ((min_le_left _ _).trans (gain_le_kappa hn hk))
      (min_le_right _ _) hx hk.le).trans_eq (mul_div_cancel₀ z hk.ne')
  apply (sq_le_sq₀ hx (by positivity)).mp
  rw [mul_pow,sq_sqrt hg,sq_sqrt (sqrt_nonneg _),sq]
  exact mul_le_mul (min_le_left _ _) hx' hx hg

theorem relative_tail {p : Triple} (hr : dyadic p.2.2 ≤ dyadic p.1) :
    tail (relativeIndex p) = √(√(dyadic p.2.2 / dyadic p.1)) := by
  have h : relativeIndex p ≤ 0 := sub_nonpos.mpr
    ((zpow_le_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hr)
  have he : decay (relativeIndex p) = dyadic (relativeIndex p) := by simpa using decay_eq h
  rw [← relative_index_value,← he,decay,sqrt_halves,tail]
  symm
  apply (sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr
  rw [← pow_mul,mul_comm,pow_mul,sq_sqrt (by positivity)]


end Flandrin.OpposingTemporal.Stationary.Low.Comparable
