module
public import Mathlib.Algebra.Order.Star.Real
public import QMetric

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
variable {n:Type*} [Fintype n] [DecidableEq n]
def shiftCenter (Q:Matrix n n ℝ) (l:n→ℝ) := (-1/2:ℝ)•(Q⁻¹ *ᵥ l)
theorem qdot_sub_diag (Q:Matrix n n ℝ) (hs:Qᵀ=Q) (x v:n→ℝ) :
    qdot Q (x-v) (x-v)=qdot Q x x-2*qdot Q x v+qdot Q v v := by
  unfold qdot
  rw [Matrix.mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub]
  have h:=qdot_swap Q hs v x; unfold qdot at h; rw [h]; ring
theorem qdot_center (Q:Matrix n n ℝ) (h:Q.PosDef) (l x:n→ℝ) :
    qdot Q x (shiftCenter Q l)=(-1/2:ℝ)*(x ⬝ᵥ l) := by
  simp only [qdot,shiftCenter,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv Q (isUnit_iff_ne_zero.mpr h.det_pos.ne'),Matrix.one_mulVec,dotProduct_smul,smul_eq_mul]
theorem centered_affine_quad (Q:Matrix n n ℝ) (h:Q.PosDef) (l x:n→ℝ) (k:ℝ) :
    qdot Q x x + (x ⬝ᵥ l) + k =
    qdot Q (x-shiftCenter Q l) (x-shiftCenter Q l) - qdot Q (shiftCenter Q l) (shiftCenter Q l)+k := by
  rw [qdot_sub_diag Q (by simpa using h.isHermitian.eq),qdot_center Q h]; ring
theorem qdot_identity (x:n→ℝ) : qdot (1:Matrix n n ℝ) x x=∑i,(x i)^2 := by
  simp [qdot,dotProduct,pow_two]
theorem qdot_small_diagonal (Q:Matrix n n ℝ) (x:n→ℝ) (e:ℝ) :
    qdot (Q+e•1) x x=qdot Q x x+e*qdot 1 x x := by
  simp [qdot,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,dotProduct_add,dotProduct_smul]
theorem regular_posDef (Q:Matrix n n ℝ) (h:Q.PosSemidef) (e:ℝ) (he:0<e) : (Q+e•1).PosDef := by
  exact Matrix.PosDef.posSemidef_add h ((Matrix.PosDef.one (n:=n) (R:=ℝ)).smul he)
#print axioms centered_affine_quad
#print axioms regular_posDef
end
end Flandrin
