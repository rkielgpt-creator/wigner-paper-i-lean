module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section

/-! The strict complex power test in the planar flat-model argument. -/
noncomputable section
namespace Wigner.Oval

theorem flat_power_complex_growth {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 4 ≤ k) :
    ∃ x d : ℝ, a*x^k < ((a : ℂ) * ((x : ℂ) + (d : ℂ)*Complex.I)^k).re := by
  have hkR : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hkP : 0 < (k : ℝ) := by linarith
  let t := 2*Real.pi/(k : ℝ)
  have ht : 0 < t := div_pos (by positivity) hkP
  have ht' : t ≤ Real.pi/2 := by
    apply (div_le_iff₀ hkP).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hkR) Real.pi_pos.le]
  let z := Complex.exp ((t : ℂ)*Complex.I)
  have hzK : z^k = 1 := by
    dsimp only [z,t]
    rw [← Complex.exp_natCast_mul]
    push_cast
    have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
    convert Complex.exp_two_pi_mul_I using 2
    field_simp
  have hzRe : z.re = Real.cos t := by
    rw [show z = Complex.exp ((t : ℂ)*Complex.I) from rfl, Complex.exp_mul_I]
    simp [← Complex.ofReal_cos]
  have h0 : 0 ≤ z.re := by
    rw [hzRe]
    exact Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos],ht'⟩
  have h1 : z.re < 1 := by
    rw [hzRe, ← Real.cos_zero]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl ht' ht
  have hp : z.re^k < 1 := by
    simpa using pow_lt_pow_left₀ h1 h0 (show k ≠ 0 by omega)
  use z.re,z.im
  rw [Complex.re_add_im, hzK, mul_one, Complex.ofReal_re]
  nlinarith [mul_pos ha (sub_pos.mpr hp)]

theorem flat_spectral_ratio_impossible {a : ℝ} (ha : 0 < a) {k : ℕ} (hk : 4 ≤ k) :
    ¬ ∀ x d l : ℝ, |d| < l →
      Real.exp (4*l*(((a : ℂ) * ((x : ℂ) + (d : ℂ)*Complex.I)^k).re - a*x^k))
        ≤ l^2/(l^2-d^2) := by
  intro h
  obtain ⟨x,d,hd⟩ := flat_power_complex_growth ha hk
  let g := ((a : ℂ) * ((x : ℂ) + (d : ℂ)*Complex.I)^k).re - a*x^k
  have hg : 0 < g := sub_pos.mpr hd
  obtain ⟨l,hl⟩ := exists_gt (max (2*|d|) (1/(4*g)))
  have hlD : 2*|d| < l := (le_max_left _ _).trans_lt hl
  have hlG : 1/(4*g) < l := (le_max_right _ _).trans_lt hl
  have hD : |d| < l := by linarith [abs_nonneg d]
  have hG : 1 < 4*l*g := by
    have hs := (div_lt_iff₀ (show 0 < 4*g by positivity)).1 hlG
    nlinarith only [hs]
  have hSquare : (2*|d|)^2 < l^2 :=
    pow_lt_pow_left₀ hlD (by positivity) (by decide)
  have hDsquare : 4*d^2 < l^2 := by
    calc
      4*d^2 = (2*|d|)^2 := by rw [mul_pow, sq_abs]; ring
      _ < l^2 := hSquare
  have hDen : 0 < l^2-d^2 := by nlinarith [sq_nonneg d]
  have hRatio : l^2/(l^2-d^2) ≤ 2 := (div_le_iff₀ hDen).2 (by nlinarith [sq_nonneg d])
  have hExp : 2 < Real.exp (4*l*g) := by
    linarith [Real.add_one_le_exp (4*l*g)]
  exact (not_le_of_gt hExp) ((h x d l hD).trans hRatio)

#print axioms flat_power_complex_growth
#print axioms flat_spectral_ratio_impossible

end Wigner.Oval
