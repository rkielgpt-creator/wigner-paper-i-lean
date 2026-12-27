module
public import CoherentFubini
public import RidgeOperator

@[expose] public section

/-! Coherent ridge quantization on the full physical L² space, in weak form. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

def vacuumSmear (h : ℝ) (j : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ q, j q * (vacuumDensity h (x-q):ℂ)

variable {h : ℝ} (hh : 0 < h) {j : ℝ → ℂ} (hj : Measurable j) {M : ℝ}
  (hM : ∀ q, ‖j q‖ ≤ M)

include hj in
theorem vacuumSmear_measurable (h : ℝ) : Measurable (vacuumSmear h j) := by
  have hc : Continuous (fun p : ℝ × ℝ => (vacuumDensity h (p.1-p.2):ℂ)) :=
    Complex.continuous_ofReal.comp ((vacuumDensity_continuous h).comp
      (continuous_fst.sub continuous_snd))
  exact (StronglyMeasurable.integral_prod_right
    (f := fun x q => j q * (vacuumDensity h (x-q):ℂ))
    ((hj.comp measurable_snd).mul hc.measurable).stronglyMeasurable).measurable

include hh hM in
theorem vacuumSmear_bound (x : ℝ) : ‖vacuumSmear h j x‖ ≤ M := by
  have hi : Integrable (fun q => vacuumDensity h (x-q)) :=
    Integrable.of_integral_ne_zero (by rw [vacuumDensity_shift_mass hh]; norm_num)
  unfold vacuumSmear
  refine (norm_integral_le_of_norm_le (hi.const_mul M) ?_).trans ?_
  · filter_upwards with q
    rw [norm_mul, Complex.norm_of_nonneg (vacuumDensity_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (hM q) (vacuumDensity_nonneg _ _)
  rw [integral_const_mul, vacuumDensity_shift_mass hh, mul_one]

include hh hj hM in
private theorem smear_integral (f g : WaveSpace) :
    (∫ q, j q * ∫ x, (vacuumDensity h (x-q):ℂ) * (f x * conj (g x))) =
      ∫ x, vacuumSmear h j x * (f x * conj (g x)) := by
  have hi : Integrable (fun p : ℝ × ℝ =>
      j p.1 * ((vacuumDensity h (p.2-p.1):ℂ) * (f p.2 * conj (g p.2)))) (volume.prod volume) :=
    (vacuum_pair_integrable hh f g).bdd_mul (hj.comp measurable_fst).aestronglyMeasurable
      (Eventually.of_forall fun p => hM p.1)
  simp_rw [← integral_const_mul]
  rw [integral_integral_swap hi]
  simp_rw [← mul_assoc, integral_mul_const, vacuumSmear]

theorem coherentV_ridge_integrable (t : ℝ) (f g : WaveSpace) (hj : Measurable j)
    (hM : ∀ q, ‖j q‖ ≤ M) :
    Integrable (fun z => j (lineProjection t z) * (coherentV hh f z * conj (coherentV hh g z))) := by
  have hc : Continuous (lineProjection t) := by unfold lineProjection; fun_prop
  exact (coherentV_cross_integrable hh f g).bdd_mul (hj.comp hc.measurable).aestronglyMeasurable
    (Eventually.of_forall fun z => hM _)

include hj hM in
theorem coherentV_ridge (t : ℝ) (f g : WaveSpace) :
    (∫ z, j (lineProjection t z) * (coherentV hh f z * conj (coherentV hh g z)) ∂coherentMeasure h) =
      ∫ x, vacuumSmear h j x *
        (oscillatorRotation hh t f x * conj (oscillatorRotation hh t g x)) := by
  have hi := ((planeChart_mp t).integrable_comp_emb (planeChart t).measurableEmbedding).mpr
    (coherentV_ridge_integrable hh t f g hj hM)
  rw [Measure.volume_eq_prod, Function.comp_def] at hi
  rw [coherentMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    Complex.real_smul, ← (planeChart_mp t).integral_comp (planeChart t).measurableEmbedding,
    Measure.volume_eq_prod, integral_prod _ hi]
  simp only [planeChart_apply, lineProjection_ray,
    coherentV_cross_ray, integral_const_mul, coherentV_momentum]
  rw [← smear_integral hh hj hM]
  simp_rw [mul_left_comm (j _) ((2*π*h:ℝ):ℂ), integral_const_mul]
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

include hj hM in
theorem coherentV_ridge_inner (t : ℝ) (f g : WaveSpace) :
    (∫ z, j (lineProjection t z) * (coherentV hh f z * conj (coherentV hh g z)) ∂coherentMeasure h) =
      inner ℂ g (ridgeOperator (vacuumSmear_measurable hj h)
        (vacuumSmear_bound hh hM) hh t f) := by
  rw [ridgeOperator_inner, coherentV_ridge hh hj hM]

#print axioms vacuumSmear_measurable
#print axioms vacuumSmear_bound
#print axioms coherentV_ridge
#print axioms coherentV_ridge_inner
end Wigner.Fock
