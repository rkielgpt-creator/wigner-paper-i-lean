module
public import SupplementGraphStrip

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator
variable {P Q : Mat d} {u : ℝ × ℝ} {y : ℝ}

theorem strip_infty (ha : u.1 = 0) (hi : IsUnit (denominator P Q u y).det) :
    stripMatrix P Q u y = -1 := by
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr hi).mul_left_cancel
  rw [stripMatrix,←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul]
  simp [denominator,ha]

theorem strip_axis_invertible (hp : P.PosDef) (Q : Mat d) (hu : u ≠ 0) :
    IsUnit (stripMatrix P Q u 0).det := by
  have hi := denominator_axis hp Q hu
  by_cases ha : u.1 = 0
  · rw [strip_infty ha hi]
    exact (Matrix.isUnit_iff_isUnit_det _).mp isUnit_one.neg
  have hs : P.IsSymm := by simpa [Matrix.IsSymm] using hp.isHermitian.eq
  have hg := (denominator_good ha).mp hi
  simp only [good,mix,zero_smul,add_zero] at hg
  rw [strip_rescale ha hi,coeffC,mix,zero_smul,add_zero]
  exact SymplecticGroup.symplectic_det (cayley_symplectic (hs.smul _) hg)

theorem stripCurve_zero (hp : P.PosDef) (Q : Mat d) (hu : u ≠ 0) :
    stripCurve P Q u 0 = 1 :=
  Matrix.nonsing_inv_mul _ (strip_axis_invertible hp Q hu)

theorem stripCurve_eq (hp : P.PosDef) (hu : u ≠ 0)
    (ha : u.1 ≠ 0) (hi : IsUnit (denominator P Q u y).det) :
    stripCurve P Q u y = relativeAxis P Q (u.2/u.1) y := by
  rw [stripCurve,strip_rescale ha hi,strip_rescale ha (denominator_axis hp Q hu)]
  rfl

theorem stripCurve_symplectic (hp : P.PosDef) (hq : Q.IsSymm) (hu : u ≠ 0)
    (hi : IsUnit (denominator P Q u y).det) :
    stripCurve P Q u y ∈ Matrix.symplecticGroup (Fin d) ℝ := by
  have h₀ := denominator_axis hp Q hu
  by_cases ha : u.1 = 0
  · rw [stripCurve,strip_infty ha h₀,strip_infty ha hi,Matrix.nonsing_inv_mul _
      ((Matrix.isUnit_iff_isUnit_det (-(1 : Mat d))).mp isUnit_one.neg)]
    exact one_mem _
  have hs : P.IsSymm := by simpa [Matrix.IsSymm] using hp.isHermitian.eq
  rw [stripCurve_eq hp hu ha hi]
  exact mul_mem (inv_sympl (cayley_symplectic (mix_symm hs hq _ _)
      ((denominator_good ha).mp h₀)))
    (cayley_symplectic (mix_symm hs hq _ _) ((denominator_good ha).mp hi))

#print axioms stripCurve_symplectic
end Flandrin.Graph
