module
public import HermitianCut
public import FullPSD
public import Mathlib.Analysis.InnerProductSpace.Positive

@[expose] public section
namespace Flandrin
open MeasureTheory Matrix
open scoped Matrix ComplexInnerProductSpace
noncomputable section
/-- Literal operator order form of the quadratic localization theorem: both
the upper and lower order bounds, in the usual order on Hilbert operators. -/
theorem psd_operator_order {d:ℕ} (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (h:Q.PosSemidef)
    (l:JIx (d+1)→ℝ) (k:ℝ) :
    ∃!A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),
    representsCut {x|affineEnergy Q l k x≤0} A ∧ IsSelfAdjoint A ∧
    -1≤A ∧ A≤1 ∧ ‖A‖≤1 := by
  obtain ⟨A,⟨hn,he⟩,_⟩:=psd_physical_localization Q h l k
  have hsa:=representsCut_selfadjoint he
  have upper (B:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)) (hs:(B:PhysicalH (d+1)→ₗ[ℂ]PhysicalH (d+1)).IsSymmetric) (hb:‖B‖≤1) : B≤1 := by
    change (1-B).IsPositive; constructor
    · intro x y
      change ⟪x-B x,y⟫=⟪x,y-B y⟫
      rw [inner_sub_left,inner_sub_right]
      exact congrArg (fun v:ℂ=>⟪x,y⟫-v) (hs x y)
    · intro x
      change 0≤RCLike.re ⟪x-B x,x⟫
      rw [inner_sub_left,map_sub,inner_self_eq_norm_sq]
      have hbx : ‖B x‖≤‖x‖ := (B.le_opNorm x).trans ((mul_le_mul_of_nonneg_right hb (norm_nonneg x)).trans_eq (one_mul _))
      have HH := (re_inner_le_norm (𝕜:=ℂ) (B x) x).trans (mul_le_mul_of_nonneg_right hbx (norm_nonneg x))
      nlinarith
  have hsa' : (A:PhysicalH (d+1)→ₗ[ℂ]PhysicalH (d+1)).IsSymmetric := hsa.isSymmetric
  have hneg : ((-A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)):PhysicalH (d+1)→ₗ[ℂ]PhysicalH (d+1)).IsSymmetric := by
    intro x y; change ⟪-(A x),y⟫=⟪x,-(A y)⟫; rw [inner_neg_left,inner_neg_right]; exact congrArg Neg.neg (hsa' x y)
  have hl : -1≤A := by simpa using neg_le_neg (upper (-A) hneg (by simpa using hn))
  exact ⟨A,⟨he,hsa,hl,upper A hsa' hn,hn⟩,fun B hB=>representsCut_unique hB.1 he⟩
#print axioms psd_operator_order
end
end Flandrin
