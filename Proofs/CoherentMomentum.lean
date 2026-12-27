module
public import CoherentPlancherel
public import CoherentRotation

@[expose] public section

/-! The momentum marginal of the physical coherent analysis coefficients.
The factor 2πh is the change of Fourier variable p ↦ p/(2πh). -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology FourierTransform
open scoped ComplexConjugate

def vacuumDensity (h x : ℝ) : ℝ := ‖hermite h 0 x‖ ^ 2

theorem vacuumDensity_eq (h x : ℝ) :
    vacuumDensity h x = (√(π*h))⁻¹ * Real.exp (-(x^2/h)) := by
  rw [vacuumDensity, hermite_zero_eq, norm_mul, norm_inv, Complex.norm_of_nonneg (sqrt_nonneg _),
    Complex.norm_exp, Complex.ofReal_re, mul_pow, inv_pow, sq_sqrt (sqrt_nonneg _), sq,
    ← Real.exp_add, show -(x^2/(2*h)) + -(x^2/(2*h)) = -(x^2/h) by ring]

theorem vacuumDensity_nonneg (h x : ℝ) : 0 ≤ vacuumDensity h x := sq_nonneg _

theorem vacuumDensity_continuous (h : ℝ) : Continuous (vacuumDensity h) :=
  (hermite_continuous h 0).norm.pow 2

theorem vacuumDensity_mass {h : ℝ} (hh : 0 < h) :
    (∫ x, vacuumDensity h x) = 1 := hermite_mass hh 0

theorem vacuumDensity_integrable {h : ℝ} (hh : 0 < h) : Integrable (vacuumDensity h) :=
  Integrable.of_integral_ne_zero (by rw [vacuumDensity_mass hh]; norm_num)

private def vacuumWindow (h q : ℝ) (f : WaveSpace) (x : ℝ) : ℂ :=
  f x * hermite h 0 (x-q)

private theorem window_integrable {h : ℝ} (hh : 0 < h) (q : ℝ) (f : WaveSpace) :
    Integrable (vacuumWindow h q f) := by
  have hm := (hermite_memLp hh 0).comp_measurePreserving (measurePreserving_add_right volume (-q))
  unfold vacuumWindow
  simpa only [Pi.mul_def, Function.comp, sub_eq_add_neg] using
    (Lp.memLp f).integrable_mul hm

private theorem window_memLp {h : ℝ} (hh : 0 < h) (q : ℝ) (f : WaveSpace) :
    MemLp (vacuumWindow h q f) 2 := by
  apply ((Lp.memLp f).norm.mul_const (√(√(π*h)))⁻¹).mono'
    (window_integrable hh q f).aestronglyMeasurable
  filter_upwards with x
  rw [vacuumWindow, norm_mul]
  exact mul_le_mul_of_nonneg_left (hermite_zero_bound h (x-q) hh) (norm_nonneg _)

private theorem coherentV_window {h : ℝ} (hh : 0 < h) (f : WaveSpace) (q p : ℝ) :
    coherentV hh f (coordinate q p) =
      conj (oscillation h p (q/2)) * 𝓕 (vacuumWindow h q f) (p/(2*π*h)) := by
  rw [coherentV_integral, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  have he : oscillation h p (x-q/2) = conj (oscillation h p (q/2)) *
      Complex.exp (((-2*π*x*(p/(2*π*h)):ℝ):ℂ)*Complex.I) := by
    simp only [oscillation, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    congr 1
    have hp : (π:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
    have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
    push_cast
    field_simp
    ring
  have hr : (coordinate q p).re = q := by simp [coordinate]
  have hi : (coordinate q p).im = p := by simp [coordinate]
  rw [vacuumWave, hr, hi, map_mul, starRingEnd_self_apply, hermite_real, he,
    smul_eq_mul, vacuumWindow]
  ring

private theorem coherentV_window_cross {h : ℝ} (hh : 0 < h) (f g : WaveSpace) (q p : ℝ) :
    coherentV hh f (coordinate q p) * conj (coherentV hh g (coordinate q p)) =
      𝓕 (vacuumWindow h q f) (p/(2*π*h)) * conj (𝓕 (vacuumWindow h q g) (p/(2*π*h))) := by
  rw [coherentV_window, coherentV_window, map_mul, mul_mul_mul_comm,
    Complex.mul_conj', RCLike.norm_conj, oscillation_norm]
  simp

theorem coherentV_momentum_integrable {h : ℝ} (hh : 0 < h) (f g : WaveSpace) (q : ℝ) :
    Integrable (fun p => coherentV hh f (coordinate q p) * conj (coherentV hh g (coordinate q p))) := by
  simp_rw [coherentV_window_cross]
  have ht (u : WaveSpace) := packet_fourier_memLp (window_integrable hh q u) (window_memLp hh q u)
  apply (integrable_comp_div_iff (fun y =>
      𝓕 (vacuumWindow h q f) y * conj (𝓕 (vacuumWindow h q g) y))
      (show 2*π*h ≠ 0 by positivity)).mpr
  simpa only [Pi.mul_def, Pi.star_def, Complex.star_def] using (ht f).integrable_mul (ht g).star

theorem coherentV_momentum {h : ℝ} (hh : 0 < h) (f g : WaveSpace) (q : ℝ) :
    (∫ p, coherentV hh f (coordinate q p) * conj (coherentV hh g (coordinate q p))) =
      ((2*π*h:ℝ):ℂ) * ∫ x, (vacuumDensity h (x-q):ℂ) * (f x * conj (g x)) := by
  simp_rw [coherentV_window_cross]
  rw [Measure.integral_comp_div (fun y =>
      𝓕 (vacuumWindow h q f) y * conj (𝓕 (vacuumWindow h q g) y)) (2*π*h),
    abs_of_pos (show 0 < 2*π*h by positivity), Complex.real_smul,
    packet_plancherel (window_integrable hh q f) (window_memLp hh q f)
      (window_integrable hh q g) (window_memLp hh q g)]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  rw [vacuumWindow, vacuumWindow, map_mul, mul_mul_mul_comm, Complex.mul_conj' (hermite h 0 _),
    vacuumDensity, Complex.ofReal_pow, mul_comm]

#print axioms vacuumDensity_eq
#print axioms coherentV_momentum_integrable
#print axioms coherentV_momentum
end Wigner.Fock
