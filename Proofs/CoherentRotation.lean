module
public import PlaneChart

@[expose] public section

/-! The physical coherent transform in the Weyl displacement convention.
Its Hermite coefficients determine the phase of oscillator rotations exactly. -/
noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology
open scoped ComplexConjugate

def vacuumWave (h : ℝ) (z : ℂ) (x : ℝ) : ℂ :=
  conj (oscillation h z.im (x-z.re/2)) * hermite h 0 (x-z.re)

theorem vacuumWave_norm (h : ℝ) (z : ℂ) (x : ℝ) :
    ‖vacuumWave h z x‖ = ‖hermite h 0 (x-z.re)‖ := by
  rw [vacuumWave, norm_mul, RCLike.norm_conj, oscillation_norm, one_mul]

theorem vacuumWave_memLp {h : ℝ} (hh : 0 < h) (z : ℂ) :
    MemLp (vacuumWave h z) 2 := by
  have hc : Continuous (vacuumWave h z) := by
    unfold vacuumWave oscillation
    have := hermite_continuous h 0
    fun_prop
  have hs := (hermite_memLp hh 0).comp_measurePreserving
    (measurePreserving_add_right volume (-z.re))
  apply hs.mono hc.aestronglyMeasurable
  filter_upwards with x
  simp only [vacuumWave_norm, Function.comp_apply, sub_eq_add_neg, le_refl]

def coherentState {h : ℝ} (hh : 0 < h) (z : ℂ) : WaveSpace :=
  (vacuumWave_memLp hh z).toLp _

theorem coherentState_ae {h : ℝ} (hh : 0 < h) (z : ℂ) :
    ⇑(coherentState hh z) =ᵐ[volume] vacuumWave h z :=
  (vacuumWave_memLp hh z).coeFn_toLp

def coherentV {h : ℝ} (hh : 0 < h) (f : WaveSpace) (z : ℂ) : ℂ :=
  inner ℂ (coherentState hh z) f

theorem coherentV_integral {h : ℝ} (hh : 0 < h) (f : WaveSpace) (z : ℂ) :
    coherentV hh f z = ∫ x, f x * conj (vacuumWave h z x) := by
  rw [coherentV, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coherentState_ae hh z] with x hx
  rw [hx, RCLike.inner_apply]

theorem coherentV_measurable {h : ℝ} (hh : 0 < h) (f : WaveSpace) :
    Measurable (coherentV hh f) := by
  simp_rw [show coherentV hh f = fun z => ∫ x, f x * conj (vacuumWave h z x) from
    funext (coherentV_integral hh f)]
  have hc : Continuous (fun p : ℂ × ℝ => conj (vacuumWave h p.1 p.2)) := by
    unfold vacuumWave oscillation
    have := hermite_continuous h 0
    fun_prop
  exact (StronglyMeasurable.integral_prod_right
    (f := fun z x => f x * conj (vacuumWave h z x))
    (((Lp.stronglyMeasurable f).comp_measurable measurable_snd).mul hc.stronglyMeasurable)).measurable

def coherentArg (h : ℝ) (z : ℂ) : ℂ := (√(2/h):ℂ) / 2 * conj z

private theorem vacuum_factor {h : ℝ} (hh : 0 < h) (z : ℂ) (x : ℝ) :
    conj (vacuumWave h z x) =
      Complex.exp ((-(‖z‖^2/(4*h)):ℝ) : ℂ) * coherent h (coherentArg h z) x := by
  have he : conj z = z.re - (z.im : ℂ) * Complex.I := by apply Complex.ext <;> simp
  have ht : (√(2/h):ℂ)^2 = 2/(h:ℂ) := by
    exact_mod_cast (Real.sq_sqrt (show (0:ℝ) ≤ 2/h by positivity))
  rw [vacuumWave, map_mul, starRingEnd_self_apply, hermite_real, hermite_zero_eq,
    oscillation, coherent, packet, coherentArg, he, Complex.sq_norm, Complex.normSq_apply,
    mul_left_comm, ← Complex.exp_add, mul_left_comm (Complex.exp _), ← Complex.exp_add]
  congr 2
  push_cast
  generalize (√(2/h):ℂ) = T at ht ⊢
  ring_nf
  simp only [ht, Complex.I_sq]
  ring

theorem coherentV_hasSum {h : ℝ} (hh : 0 < h) (f : WaveSpace) (z : ℂ) :
    HasSum (fun n => Complex.exp ((-(‖z‖^2/(4*h)):ℝ) : ℂ) *
      (weight (coherentArg h z) n * inner ℂ (hermiteLp hh n) f)) (coherentV hh f z) := by
  rw [coherentV_integral]
  simp_rw [vacuum_factor hh, mul_left_comm (f _), integral_const_mul]
  exact (coherent_integral_hasSum hh _ _).mul_left _

theorem coherentV_rotation {h : ℝ} (hh : 0 < h) (f : WaveSpace) (t : ℝ) (z : ℂ) :
    coherentV hh (oscillatorRotation hh t f) z =
      oscillatorPhase t 0 * coherentV hh f (circleMap 0 1 t * z) := by
  apply (coherentV_hasSum hh _ _).unique
  apply ((coherentV_hasSum hh f (circleMap 0 1 t * z)).mul_left _).congr_fun
  intro n
  have harg : coherentArg h (circleMap 0 1 t * z) = conj (circleMap 0 1 t) * coherentArg h z := by
    rw [coherentArg, coherentArg, map_mul, mul_left_comm]
  have hi : inner ℂ (hermiteLp hh n) (oscillatorRotation hh t f) =
      oscillatorPhase t n * inner ℂ (hermiteLp hh n) f := rotated_inner hh t f n
  rw [hi, oscillatorPhase_factor t n, norm_mul, show ‖circleMap 0 1 t‖ = 1 by simp,
    one_mul, harg, weight, weight, mul_pow]
  ring

theorem coherentV_cross_ray {h : ℝ} (hh : 0 < h) (f g : WaveSpace) (t q p : ℝ) :
    coherentV hh f (ray t q p) * conj (coherentV hh g (ray t q p)) =
      coherentV hh (oscillatorRotation hh t f) (coordinate q p) *
      conj (coherentV hh (oscillatorRotation hh t g) (coordinate q p)) := by
  rw [ray, coherentV_rotation, coherentV_rotation, map_mul, mul_mul_mul_comm,
    Complex.mul_conj', oscillatorPhase_unit]
  simp

#print axioms coherentV_integral
#print axioms coherentV_measurable
#print axioms coherentV_rotation
#print axioms coherentV_cross_ray
end Wigner.Fock
