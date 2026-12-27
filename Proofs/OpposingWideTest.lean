module
public import OpposingWideDecay

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingCutoff.Small
open scoped Real ComplexConjugate

def wideOutside (a b : ℝ) : EnergyMask where
  fn t := 1-(annularMask a b).fn t
  smooth := contDiff_const.sub (annularMask a b).smooth
  unit t := ⟨sub_nonneg.mpr ((annularMask a b).unit t).2,
    sub_le_self _ ((annularMask a b).unit t).1⟩

def wideTest (a b : ℝ) (f g : Space Four) (z : Four × Four) : ℂ :=
  f z.1 * ((wideOutside a b).fn (‖z.1‖^2):ℂ) * conj (g z.2)

def wideMajor (f g : Space Four) (z : Four × Four) : ℝ :=
  (‖f z.1‖ * wideDecay z.1) * (‖g z.2‖ * wideDecay z.2)

theorem wide_major_integrable (f g : Space Four) :
    Integrable (wideMajor f g) (volume.prod volume) :=
  (wide_decay_weight f).1.mul_prod (wide_decay_weight g).1

theorem wide_major_mass (f g : Space Four) :
    ∫ z, wideMajor f g z ∂volume.prod volume ≤ wideDecayNorm^2 * ‖f‖ * ‖g‖ := by
  have hD : 0 ≤ wideDecayNorm := norm_nonneg _
  unfold wideMajor
  rw [integral_prod_mul (fun x => ‖f x‖ * wideDecay x) (fun x => ‖g x‖ * wideDecay x)]
  refine (mul_le_mul (wide_decay_weight f).2 (wide_decay_weight g).2
    (integral_nonneg fun x => mul_nonneg (norm_nonneg _) (wideDecay_pos x).le) (by positivity)).trans_eq ?_
  ring

theorem wide_test_measurable (a b : ℝ) (f g : Space Four) : Measurable (wideTest a b f g) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  have hm := (wideOutside a b).smooth.continuous.measurable
  unfold wideTest
  fun_prop

theorem wide_test_bound {D : ℝ} {z : Four × Four} {v : ℂ}
    (a b : ℝ) (f g : Space Four)
    (h : ‖v‖ ≤ D * wideDecay z.2 * wideDecay z.1) :
    ‖wideTest a b f g z * v‖ ≤ D * wideMajor f g z := by
  have hm := (wideOutside a b).unit (‖z.1‖^2)
  rw [wideTest,norm_mul,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hm.1]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (norm_nonneg _) hm.2) (norm_nonneg _)) h
    (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold wideMajor
  ring

theorem wide_test_inside {a b : ℝ} (ha : 0 < a) (f g : Space Four) {z : Four × Four}
    (hl : a ≤ ‖z.1‖) (hu : ‖z.1‖ ≤ b) : wideTest a b f g z = 0 := by
  simp [wideTest,wideOutside,annularMask_one ha hl hu]

#print axioms wide_major_integrable
#print axioms wide_major_mass
#print axioms wide_test_measurable
#print axioms wide_test_bound
#print axioms wide_test_inside
end Wigner.Opposing.Tube
