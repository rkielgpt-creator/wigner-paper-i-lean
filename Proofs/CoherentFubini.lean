module
public import CoherentMomentum

@[expose] public section

/-! Absolute convergence on the physical plane. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

theorem vacuumDensity_shift_integrable {h : ℝ} (hh : 0 < h) (x : ℝ) :
    Integrable (fun q => (vacuumDensity h (x-q) : ℂ)) :=
  ((Measure.measurePreserving_sub_left volume x).integrable_comp_of_integrable
    (vacuumDensity_integrable hh)).ofReal

theorem vacuumDensity_shift_mass {h : ℝ} (hh : 0 < h) (x : ℝ) :
    (∫ q, vacuumDensity h (x-q)) = 1 := by
  rw [integral_sub_left_eq_self (vacuumDensity h) volume x, vacuumDensity_mass hh]

private theorem vacuum_kernel_integrable {h : ℝ} (hh : 0 < h) {u : ℝ → ℂ}
    (hu : Measurable u) (hi : Integrable u) :
    Integrable (fun p : ℝ × ℝ =>
      (vacuumDensity h (p.2-p.1):ℂ) * u p.2) (volume.prod volume) := by
  have hc : Continuous (fun p : ℝ × ℝ => (vacuumDensity h (p.2-p.1):ℂ)) :=
    Complex.continuous_ofReal.comp ((vacuumDensity_continuous h).comp
      (continuous_snd.sub continuous_fst))
  have hs : Measurable (fun p : ℝ × ℝ =>
      (vacuumDensity h (p.2-p.1):ℂ) * u p.2) :=
    hc.measurable.mul (hu.comp measurable_snd)
  apply (integrable_prod_iff' hs.aestronglyMeasurable).mpr
  constructor
  · filter_upwards with x
    exact (vacuumDensity_shift_integrable hh x).mul_const (u x)
  · simp only [norm_mul, Complex.norm_of_nonneg (vacuumDensity_nonneg _ _), integral_mul_const,
      vacuumDensity_shift_mass hh, one_mul]
    exact hi.norm

theorem vacuum_pair_integrable {h : ℝ} (hh : 0 < h) (f g : WaveSpace) :
    Integrable (fun p : ℝ × ℝ =>
      (vacuumDensity h (p.2-p.1):ℂ) * (f p.2 * conj (g p.2))) (volume.prod volume) := by
  apply vacuum_kernel_integrable hh (u := fun x => f x * conj (g x))
  · exact (Lp.stronglyMeasurable f).measurable.mul
      (Complex.continuous_conj.measurable.comp (Lp.stronglyMeasurable g).measurable)
  · simpa only [Pi.mul_def, Pi.star_def, Complex.star_def] using
      (Lp.memLp f).integrable_mul (Lp.memLp g).star

private theorem coherentV_p_sq {h : ℝ} (hh : 0 < h) (f : WaveSpace) (q : ℝ) :
    Integrable (fun p => ‖coherentV hh f (coordinate q p)‖^2) := by
  have hi := (coherentV_momentum_integrable hh f f q).norm
  simpa only [norm_mul, RCLike.norm_conj, sq] using hi

private theorem coherentV_p_sq_value {h : ℝ} (hh : 0 < h) (f : WaveSpace) (q : ℝ) :
    (∫ p, ‖coherentV hh f (coordinate q p)‖^2) =
      ‖((2*π*h:ℝ):ℂ) * ∫ x, (vacuumDensity h (x-q):ℂ) * (f x * conj (f x))‖ := by
  rw [← coherentV_momentum hh]
  simp_rw [Complex.mul_conj', ← Complex.ofReal_pow, integral_complex_ofReal]
  rw [Complex.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]

theorem coherentV_memLp_volume {h : ℝ} (hh : 0 < h) (f : WaveSpace) :
    MemLp (coherentV hh f) 2 := by
  apply (memLp_two_iff_integrable_sq_norm (coherentV_measurable hh f).aestronglyMeasurable).mpr
  rw [← (planeChart_mp 0).integrable_comp_emb (planeChart 0).measurableEmbedding,
    Measure.volume_eq_prod]
  have he (p : ℝ × ℝ) : planeChart 0 p = coordinate p.1 p.2 := by
    rw [planeChart_apply, ray]; simp [circleMap_zero]
  simp only [Function.comp_def, he]
  have hc : Continuous (fun p : ℝ × ℝ => coordinate p.1 p.2) := by unfold coordinate; fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => ‖coherentV hh f (coordinate p.1 p.2)‖^2) :=
    ((coherentV_measurable hh f).comp hc.measurable).norm.pow_const 2
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  refine ⟨Eventually.of_forall (coherentV_p_sq hh f), ?_⟩
  simp only [Real.norm_of_nonneg (sq_nonneg _), coherentV_p_sq_value hh f]
  exact ((vacuum_pair_integrable hh f f).integral_prod_left.const_mul _).norm

def coherentMeasure (h : ℝ) : Measure ℂ := ENNReal.ofReal (2*π*h)⁻¹ • volume

theorem coherentV_memLp {h : ℝ} (hh : 0 < h) (f : WaveSpace) :
    MemLp (coherentV hh f) 2 (coherentMeasure h) :=
  (coherentV_memLp_volume hh f).smul_measure ENNReal.ofReal_ne_top

theorem coherentV_cross_integrable {h : ℝ} (hh : 0 < h) (f g : WaveSpace) :
    Integrable (fun z => coherentV hh f z * conj (coherentV hh g z)) := by
  simpa only [Pi.mul_def, Pi.star_def, Complex.star_def] using
    (coherentV_memLp_volume hh f).integrable_mul (coherentV_memLp_volume hh g).star

#print axioms vacuum_pair_integrable
#print axioms coherentV_memLp
#print axioms coherentV_cross_integrable
end Wigner.Fock
