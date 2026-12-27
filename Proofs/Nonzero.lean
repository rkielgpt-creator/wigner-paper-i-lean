module
public import Transport

@[expose] public section
namespace Flandrin
open MeasureTheory Complex
open scoped ComplexInnerProductSpace
noncomputable section
theorem gaussProf_ne_zero {d:ℕ} (x:PhaseX d) : gaussProf x≠0 := by
  unfold gaussProf; apply mul_ne_zero
  · apply pow_ne_zero; apply div_ne_zero <;> apply Complex.ofReal_ne_zero.mpr
    · exact (Real.sqrt_pos.mpr Real.pi_pos).ne'
    · exact Real.pi_ne_zero
  · exact Complex.ofReal_ne_zero.mpr (Real.exp_ne_zero _)
theorem squeezed_extremizer_nonzero {d:ℕ} (g:PhysicalH d) (T:PhaseX d→PhaseX d)
    (h:∀x,wignerPhase g g x=gaussProf (T x)) : g≠0 := by
  intro hz; subst g
  exact gaussProf_ne_zero (T 0) (by simpa [literalHilbert] using (h 0).symm)
end
end Flandrin
