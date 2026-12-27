module
public import CoherentGlobalError
public import CoherentStates

@[expose] public section

/-! Quantitative tail for the coherent Toeplitz part of the physical collar. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter

variable {h : ℝ} (hh : 0 < h)

theorem coherentToeplitz_sq {a : ℂ → ℂ} (ha : Measurable a) {A : ℝ}
    (hA : ∀ z, ‖a z‖ ≤ A) (f : WaveSpace) :
    ‖coherentToeplitz hh ha hA f‖^2 ≤
      ∫ z, ‖a z * coherentV hh f z‖^2 ∂coherentMeasure h := by
  let V := (coherentAnalysis hh).toContinuousLinearMap
  let v := coherentMultiplier ha hA (coherentAnalysis hh f)
  have hv : ‖V.adjoint v‖ ≤ ‖v‖ := by
    simpa only [one_mul] using V.adjoint.le_of_opNorm_le (c := 1)
      (by rw [LinearIsometryEquiv.norm_map]; exact (coherentAnalysis hh).norm_toContinuousLinearMap_le) v
  change ‖V.adjoint v‖^2 ≤ _
  refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans_eq ?_
  rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner v v)]
  apply integral_congr_ae
  filter_upwards [coherentMultiplier_ae ha hA (coherentAnalysis hh f), coherentAnalysis_ae hh f]
    with z hz hf
  change RCLike.re (inner ℂ (v z) (v z)) = _
  rw [← @norm_sq_eq_re_inner ℂ, show v z = a z * coherentV hh f z from hz.trans (by rw [hf])]

include hh in
theorem coherent_gaussian_mass_two (z : ℂ) :
    (∫ w, exp (-(‖w-z‖^2/(4*h))) ∂coherentMeasure h) = 2 := by
  rw [coherentMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have he (w : ℂ) : -(‖w-z‖^2/(4*h)) = -(4*h)⁻¹ * ‖w-z‖^2 := by rw [div_eq_mul_inv]; ring
  simp_rw [he]
  rw [translated_gaussian (by positivity : 0 < (4*h)⁻¹) z]
  field_simp [hh.ne']
  ring

theorem coherentToeplitz_collar_tail {a : ℂ → ℂ} (ha : Measurable a) {A d : ℝ}
    (hA : ∀ w, ‖a w‖ ≤ A) (hd : 0 ≤ d)
    (z : ℂ) (hz : ∀ w, ‖w-z‖ < d → a w = 0) :
    ‖coherentToeplitz hh ha hA (coherentState hh z)‖ ≤
      A * √2 * exp (-(d^2/(8*h))) := by
  have hA' := (norm_nonneg (a z)).trans (hA z)
  let c := A^2 * exp (-(d^2/(4*h)))
  let g := fun w : ℂ => exp (-(‖w-z‖^2/(4*h)))
  have hg : Integrable g (coherentMeasure h) := by
    by_contra hn
    have hmass := coherent_gaussian_mass_two hh z
    change (∫ w, g w ∂coherentMeasure _) = 2 at hmass
    rw [integral_undef hn] at hmass
    norm_num at hmass
  have hp (w : ℂ) : ‖a w * coherentV hh (coherentState hh z) w‖^2 ≤ c * g w := by
    rcases lt_or_ge ‖w-z‖ d with hw | hw
    · rw [hz w hw, zero_mul, norm_zero]
      dsimp [c,g]
      simpa only [zero_pow (by norm_num : (2:ℕ) ≠ 0)] using
        (show 0 ≤ A^2 * exp (-(d^2/(4*h))) * exp (-(‖w-z‖^2/(4*h))) by positivity)
    · rw [norm_mul, mul_pow, coherentV_overlap, ← exp_natCast_mul]
      have hsq := pow_le_pow_left₀ hd hw 2
      have he : (2:ℝ) * -(‖w-z‖^2/(4*h)) ≤ -(d^2/(4*h)) + -(‖w-z‖^2/(4*h)) := by
        linarith only [div_le_div_of_nonneg_right hsq (show 0 ≤ 4*h by positivity)]
      refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg (a w)) (hA w) 2)
        (exp_le_exp.mpr (by simpa only [Nat.cast_ofNat] using he)) (by positivity) (by positivity)).trans_eq ?_
      dsimp [c,g]
      rw [exp_add, mul_assoc]
  let v := coherentMultiplier ha hA (coherentAnalysis hh (coherentState hh z))
  have hvi := (Lp.memLp v).integrable_norm_rpow (by norm_num) (by norm_num)
  have hi : Integrable (fun w => ‖a w * coherentV hh (coherentState hh z) w‖^2)
      (coherentMeasure h) := by
    apply hvi.congr
    filter_upwards [coherentMultiplier_ae ha hA (coherentAnalysis hh (coherentState hh z)),
      coherentAnalysis_ae hh (coherentState hh z)] with w hw he
    change ‖v w‖ ^ ENNReal.toReal 2 = _
    rw [show v w = a w * coherentV hh (coherentState hh z) w from hw.trans (by rw [he])]
    simp only [ENNReal.toReal_ofNat, rpow_two, pow_two]
  have hle := integral_mono hi (hg.const_mul c) hp
  rw [integral_const_mul, show (∫ w, g w ∂coherentMeasure h) = 2 from coherent_gaussian_mass_two hh z] at hle
  have hs := (coherentToeplitz_sq hh ha hA (coherentState hh z)).trans hle
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have hsq : (A * √2 * exp (-(d^2/(8*h))))^2 = c*2 := by
    rw [mul_pow, mul_pow, sq_sqrt (by norm_num), ← exp_natCast_mul]
    norm_num
    have he : -(2 * (d^2/(8*h))) = -(d^2/(4*h)) := by ring
    rw [he]
    dsimp [c]
    ring
  exact hs.trans_eq hsq.symm

#print axioms coherentToeplitz_collar_tail
end Wigner.Fock

namespace Wigner.Oval
open Real MeasureTheory Set Filter Wigner.Fock

theorem meanRidge_eq_real (j : ℝ × ℝ → ℝ) (z : ℂ) :
    meanRidge j z = ((meanRidge j z).re : ℂ) := by
  unfold meanRidge
  rw [integral_complex_ofReal]
  rw [show (2*(π:ℂ))⁻¹ = ↑((2*π:ℝ)⁻¹) by push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem trimmedOp_collar_tail {h : ℝ} (hh : 0 < h)
    {j : ℝ × ℝ → ℝ} (hj : Measurable j) {M d : ℝ}
    (hb : ∀ p, |j p| ≤ M) (hd : 0 ≤ d)
    (z : ℂ) (hz : ∀ w, ‖w-z‖ < d → (meanRidge j w).re = 0) :
    ‖trimmedOp hh hj hb (coherentState hh z)‖ ≤ M * √2 * exp (-(d^2/(8*h))) := by
  rw [trimmedOp_eq_coherentMean hj hb hh]
  apply coherentToeplitz_collar_tail hh _ _ hd
  intro w hw
  rw [meanRidge_eq_real, hz w hw, Complex.ofReal_zero]

#print axioms trimmedOp_collar_tail
end Wigner.Oval
