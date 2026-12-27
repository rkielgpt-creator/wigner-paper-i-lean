module
public import SupplementGraphProduct
public import WignerSupplementVdCExpansionDot

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix
variable {P Q : Mat d} {U : ℝ → Lift d} {hd : 0 < d} {x y h k : ℝ}

theorem push_sub (S A B : Mat d) : push S (A-B) = push S A - push S B := by
  rw [push,Matrix.mul_sub,Matrix.sub_mul]
  rfl

theorem push_neg (S A : Mat d) : push S (-A) = -push S A := by
  rw [push,Matrix.mul_neg,Matrix.neg_mul]
  rfl

theorem mixed_derivative
    (hx : BodyAt hd U (coeffC P Q x y) (coeffG P Q x y) x)
    (hh : BodyAt hd U (coeffC P Q (x+h) y) (coeffG P Q (x+h) y) (x+h))
    (hk : BodyAt hd U (coeffC P Q (x+k) y) (coeffG P Q (x+k) y) (x+k))
    (hj : BodyAt hd U (coeffC P Q (x+k+h) y) (coeffG P Q (x+k+h) y) (x+k+h))
    (v : FockH d) :
    ∃ z, embed hd z = relativeUnitaryDot (relativeUnitaryDot U h) k x (embed hd v) ∧
    HasDerivAt (fun t => relativeUnitaryDot (relativeUnitaryDot U h) k t (embed hd v))
      (I • symbol hd (coeffH P Q x y h k) z) x := by
  have hxs := hh.shift.inverse.mul hx.left
  have hks := hk.shift.inverse
  have hjs := (hj.shift.shift).left
  have hu := ((hxs.mul hks).mul hjs)
  simp only [push_mul,push_neg] at hu
  obtain ⟨z,hz,hdz⟩ := hu.deriv v
  refine ⟨z,hz.symm,?_⟩
  simp only [coeffH,push_sub]
  simp only [sub_eq_add_neg,←add_assoc]
  exact hdz

#print axioms mixed_derivative
end Flandrin.Graph
