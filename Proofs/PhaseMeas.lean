module
public import PacketSpace
public import Phases
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter
open scoped ComplexConjugate BigOperators
noncomputable section
abbrev PhaseX (d:ℕ) := Fin d→ℝ×ℝ
def qCoord {d:ℕ} (x:PhaseX d) : Fin d→ℝ := fun i=>(x i).1
def pCoord {d:ℕ} (x:PhaseX d) : Fin d→ℝ := fun i=>(x i).2
def wignerPhase {d:ℕ} (F G:PhysicalH d) (x:PhaseX d) := wignerN F G (qCoord x) (pCoord x)
theorem wignerPhase_meas {d:ℕ} (F G:PhysicalH d) : StronglyMeasurable (wignerPhase F G) := by
  let X := Fin d→ℝ
  let A (t:PhaseX d × X) : X := fun i=>(t.1 i).1+t.2 i/2
  let B (t:PhaseX d × X) : X := fun i=>(t.1 i).1-t.2 i/2
  let P (t:PhaseX d × X) : ℂ := Complex.exp (∑i,-(I*t.2 i*(t.1 i).2))
  have hA : Continuous A := by unfold A; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hP : Continuous P := by unfold P; fun_prop
  have H : StronglyMeasurable (fun t:PhaseX d × X=>P t * F (A t)*conj (G (B t))) :=
    (hP.stronglyMeasurable.mul ((Lp.stronglyMeasurable F).comp_measurable hA.measurable)).mul
      (Complex.continuous_conj.comp_stronglyMeasurable ((Lp.stronglyMeasurable G).comp_measurable hB.measurable))
  exact stronglyMeasurable_const.mul (H.integral_prod_right' (ν:=(volume:Measure X)))
#print axioms wignerPhase_meas
end
end Flandrin
