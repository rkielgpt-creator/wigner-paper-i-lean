module
public import OpposingExtKernel

@[expose] public section
noncomputable section
namespace Flandrin.OpposingShell
open MeasureTheory Real Set InverseCutoff OpposingGlobal OpposingGlobal.Swap OpposingCutoff.Small
open Wigner.Opposing.Tube OpposingTemporal.Stationary.Low
open scoped ComplexConjugate ComplexInnerProductSpace

def exteriorOne : EnergyMask where
  fn _ := 1
  smooth := contDiff_const
  unit _ := ⟨zero_le_one,le_rfl⟩

theorem exterior_one_apply (r : ℝ) (f : PhysicalH 4) :
    (exteriorOne.physical 4 r).position f = f := by
  apply Lp.ext
  filter_upwards [(exteriorOne.physical 4 r).position_ae f] with x hx
  rw [hx]
  simp [EnergyMask.physical,exteriorOne]

def exteriorTest (P Q : EnergyMask) (f g : OpposingCutoff.Small.Space Four) (z : Four × Four) : ℂ :=
  f z.1 * conj (g z.2) * (((P.fn (‖z.2‖^2)):ℂ) * ((Q.fn (‖z.1‖^2)):ℂ))

theorem exterior_test_measurable (P Q : EnergyMask) (f g : OpposingCutoff.Small.Space Four) :
    Measurable (exteriorTest P Q f g) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  have hg := (Lp.stronglyMeasurable g).measurable
  have hp := P.smooth.continuous.measurable
  have hq := Q.smooth.continuous.measurable
  unfold exteriorTest
  fun_prop

theorem exterior_test_bound {D : ℝ} {z : Four × Four} {v : ℂ}
    (P Q : EnergyMask) (f g : OpposingCutoff.Small.Space Four)
    (h : ‖v‖ ≤ D * wideDecay z.2 * wideDecay z.1) :
    ‖exteriorTest P Q f g z * v‖ ≤ D * wideMajor f g z := by
  have hp := P.unit (‖z.2‖^2)
  have hq := Q.unit (‖z.1‖^2)
  rw [exteriorTest,norm_mul,norm_mul,norm_mul,norm_mul,Complex.norm_conj,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hp.1,abs_of_nonneg hq.1]
  have hx := (mul_le_of_le_one_right hp.1 hq.2).trans hp.2
  refine (mul_le_mul (mul_le_of_le_one_right (by positivity) hx)
    h (norm_nonneg _) (by positivity)).trans_eq ?_
  unfold wideMajor
  ring

#print axioms exterior_one_apply
#print axioms exterior_test_measurable
#print axioms exterior_test_bound
end Flandrin.OpposingShell
