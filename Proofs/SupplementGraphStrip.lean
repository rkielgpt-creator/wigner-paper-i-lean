module
public import SupplementGraphRelative

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open Set
open scoped Matrix Matrix.Norms.Operator

/-- Homogeneous coordinates (a,b), representing the frequency x = b/a. -/
def pencil (P Q : Mat d) (u : ℝ × ℝ) (y : ℝ) := paperJ d * mix P Q u.2 (u.1*y)

def denominator (P Q : Mat d) (u : ℝ × ℝ) (y : ℝ) := u.1 • (1:Mat d) - pencil P Q u y

def stripMatrix (P Q : Mat d) (u : ℝ × ℝ) (y : ℝ) :=
  (denominator P Q u y)⁻¹ * (u.1 • (1:Mat d) + pencil P Q u y)

def stripCurve (P Q : Mat d) (u : ℝ × ℝ) (y : ℝ) :=
  (stripMatrix P Q u 0)⁻¹ * stripMatrix P Q u y

variable {P Q : Mat d} {u : ℝ × ℝ} {y : ℝ}

theorem linear_rescale (P Q : Mat d) (ha : u.1 ≠ 0) (y : ℝ) :
    pencil P Q u y = u.1 • (paperJ d * mix P Q (u.2/u.1) y) := by
  rw [pencil,← Matrix.mul_smul,mix,mix,smul_add,smul_smul,mul_div_cancel₀ _ ha,smul_smul]

theorem denominator_rescale (P Q : Mat d) (ha : u.1 ≠ 0) (y : ℝ) :
    (denominator P Q u y).det =
      u.1^(2*d) * (1 - paperJ d * mix P Q (u.2/u.1) y).det := by
  rw [denominator,linear_rescale _ _ ha,←smul_sub,Matrix.det_smul]
  simp [JIx,two_mul]

theorem denominator_good (ha : u.1 ≠ 0) : IsUnit (denominator P Q u y).det ↔
    good P Q y (u.2/u.1) := by
  rw [denominator_rescale P Q ha]
  exact IsUnit.mul_left_iff (isUnit_iff_ne_zero.mpr (pow_ne_zero _ ha))

theorem strip_rescale (ha : u.1 ≠ 0) (hi : IsUnit (denominator P Q u y).det) :
    stripMatrix P Q u y = coeffC P Q (u.2/u.1) y := by
  apply ((Matrix.isUnit_iff_isUnit_det _).mpr hi).mul_left_cancel
  rw [stripMatrix,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hi,Matrix.one_mul]
  have hg := (denominator_good ha).mp hi
  rw [denominator,linear_rescale _ _ ha,←smul_add,←smul_sub,Matrix.smul_mul,
    coeffC,cayley,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hg,Matrix.one_mul]

theorem denominator_axis (hP : P.PosDef) (Q : Mat d) (hu : u ≠ 0) :
    IsUnit (denominator P Q u 0).det := by
  by_cases ha : u.1 = 0
  · have hb : u.2 ≠ 0 := fun h => hu (Prod.ext ha h)
    have hj : IsUnit (paperJ d) := isUnit_of_mul_isUnit_left
      (show IsUnit (paperJ d * paperJ d) by rw [paperJ_sq];exact isUnit_one.neg)
    simp only [denominator,pencil,mix,ha,mul_zero,zero_smul,add_zero,zero_sub]
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply IsUnit.neg
    apply hj.mul
    rw [Matrix.isUnit_iff_isUnit_det,Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hb)).mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hP.isUnit)
  rw [denominator_good ha,good,mix,zero_smul,add_zero]
  obtain ⟨f⟩ := frame_exists hP
  have hs : P.IsSymm := by simpa [Matrix.IsSymm] using hP.isHermitian.eq
  rw [cayley_det_sign (hs.smul _),f.det_eq]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (f.factor_pos _).ne')

#print axioms denominator_axis
end Flandrin.Graph
