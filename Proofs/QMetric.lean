module
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
abbrev JIx (d:ℕ) := Fin d ⊕ Fin d
def qdot {n:Type*} [Fintype n] (Q:Matrix n n ℝ) (x y:n→ℝ) := x ⬝ᵥ Q *ᵥ y
theorem qdot_swap {n:Type*} [Fintype n] (Q:Matrix n n ℝ) (h:Qᵀ=Q) (x y:n→ℝ) :
    qdot Q x y=qdot Q y x := by
  unfold qdot; simpa [h] using Matrix.dotProduct_transpose_mulVec Q x y
theorem jdot_skew {d:ℕ} (x y:JIx d→ℝ) : qdot (Matrix.J (Fin d) ℝ) x y = -qdot (Matrix.J (Fin d) ℝ) y x := by
  have h:=Matrix.dotProduct_transpose_mulVec (Matrix.J (Fin d) ℝ) x y
  rw [Matrix.J_transpose,Matrix.neg_mulVec,dotProduct_neg] at h; unfold qdot; exact neg_eq_iff_eq_neg.mp h
def metricHam {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) := Q⁻¹*Matrix.J (Fin d) ℝ
theorem qdot_ham {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (h:Q.PosDef) (x y:JIx d→ℝ) :
    qdot Q x (metricHam Q *ᵥ y)=qdot (Matrix.J (Fin d) ℝ) x y := by
  unfold qdot metricHam; rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')]
theorem metricHamiltonian_skew {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (h:Q.PosDef) (x y:JIx d→ℝ) :
    qdot Q (metricHam Q *ᵥ x) y = -qdot Q x (metricHam Q *ᵥ y) := by
  have hs : Qᵀ=Q := by simpa using h.isHermitian.eq
  rw [qdot_swap Q hs (metricHam Q *ᵥ x) y,qdot_ham _ h,qdot_ham _ h]; exact jdot_skew _ _
theorem metricHam_injective {d:ℕ} (Q:Matrix (JIx d) (JIx d) ℝ) (h:Q.PosDef) : Function.Injective (metricHam Q).mulVec := by
  apply Matrix.mulVec_injective_iff_isUnit.mpr
  apply (metricHam Q).isUnit_iff_isUnit_det.mpr
  rw [metricHam,Matrix.det_mul]
  exact (Q.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr h.det_pos.ne')).mul (Matrix.isUnit_det_J _ _)
#print axioms metricHamiltonian_skew
#print axioms metricHam_injective
end
end Flandrin
