module
public import HermiteActual

@[expose] public section
namespace Flandrin
open Complex Finset MeasureTheory
open scoped ComplexInnerProductSpace ComplexConjugate BigOperators
noncomputable section
theorem hermite_inner {d:ℕ} (a b:Fin d→ℕ) :
  ⟪physicalHermite a,physicalHermite b⟫=(if a=b then 1 else 0) := by
  classical
  rw [←(bargmann d).inner_map_map,bargmann_hermite,bargmann_hermite,lp.inner_single_left]
  by_cases h:a=b
  · subst b; simp
  · simp [h,lp.single_apply_ne _ _ _ h]
theorem hermite_orthonormal (d:ℕ) : Orthonormal ℂ (@physicalHermite d) := orthonormal_iff_ite.mpr hermite_inner
def hermiteSuperposition {d:ℕ} (I:Finset (Fin d→ℕ)) (c:(Fin d→ℕ)→ℂ) : PhysicalH d :=
  ∑k∈I,c k • physicalHermite k
theorem superposition_norm_sq {d:ℕ} (I:Finset (Fin d→ℕ)) (c:(Fin d→ℕ)→ℂ) :
   ‖hermiteSuperposition I c‖^2=∑k∈I,‖c k‖^2 := by
  classical
  have H:=(hermite_orthonormal d).inner_sum c c I
  have H':=congrArg Complex.re H
  simpa [hermiteSuperposition,inner_self_eq_norm_sq_to_K,←Complex.ofReal_pow,Complex.re_sum,Complex.mul_re,Complex.sq_norm,Complex.normSq_apply] using H'
#print axioms hermite_orthonormal
#print axioms superposition_norm_sq
end
end Flandrin