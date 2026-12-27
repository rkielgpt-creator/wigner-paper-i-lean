module
public import GenericStripDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

/-! Uniform control of the harmonic perturbation through the critical strip. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology

private theorem complex_cos_exp_bound (z : ℂ) :
    ‖Complex.cos z‖ ≤ exp |z.im| := by
  have h := norm_add_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [Complex.norm_exp, Complex.norm_exp, Complex.mul_I_re, Complex.mul_I_re,
    Complex.neg_im, neg_neg] at h
  rw [Complex.cos, norm_div, Complex.norm_ofNat]
  have ha := exp_le_exp.mpr (neg_le_abs z.im)
  have hb := exp_le_exp.mpr (le_abs_self z.im)
  linarith

/-- The prescribed perturbations converge uniformly even on the closed critical strip. -/
theorem generic_critical_norm_bound {k : ℕ} {z : ℂ}
    (hz : |z.im| ≤ log 2 / 2) :
    ‖(genericAmplitude k : ℂ) * Complex.cos (k * z)‖ ≤ (k : ℝ)^(-(1/8:ℝ)) := by
  have hA : 0 ≤ genericAmplitude k := by unfold genericAmplitude; positivity
  have ha : |((k:ℂ)*z).im| ≤ (k:ℝ)*(log 2/2) := by
    simp only [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero,
      abs_mul, Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg k)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA]
  calc
    _ ≤ genericAmplitude k * exp ((k:ℝ)*(log 2/2)) :=
      mul_le_mul_of_nonneg_left ((complex_cos_exp_bound _).trans (exp_le_exp.mpr ha)) hA
    _ = _ := by
      unfold genericAmplitude
      rw [mul_assoc, ← exp_add,
        show -(k:ℝ)*log 2/2 + (k:ℝ)*(log 2/2) = 0 by ring, exp_zero, mul_one]

theorem generic_critical_uniform_eventually {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ z : ℂ, |z.im| ≤ log 2 / 2 →
      ‖(genericAmplitude k : ℂ) * Complex.cos (k * z)‖ < ε := by
  have h := (tendsto_rpow_neg_atTop (show 0 < (1/8 : ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have he : {x : ℝ | x < ε} ∈ 𝓝 0 := gt_mem_nhds hε
  filter_upwards [h.eventually he] with k hk z hz
  exact (generic_critical_norm_bound hz).trans_lt hk

#print axioms generic_critical_norm_bound
#print axioms generic_critical_uniform_eventually

end Wigner.Oval
