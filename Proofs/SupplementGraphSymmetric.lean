module
public import SupplementGraphInfinitesimal

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix

theorem symmetric_symbol (hd : 0 < d) {R : Mat d} (hr : R.IsSymm) :
    Symmetric hd (symbol hd R) := by
  intro x y
  let V := LinearIsometryEquiv.refl ℂ (PhysicalH d)
  have hV : Covers V 1 := by
    intro v w s
    rw [Matrix.one_mulVec]
    rfl
  let F := evaluation hd V y (embed hd x)
  let G := Complex.conjCLE.toLinearEquiv.toLinearMap.comp (evaluation hd V x (embed hd y))
  have he : ∀ s, F (Matrix.vecMulVec s s) = G (Matrix.vecMulVec s s) := by
    intro s
    have ht := hV.weak_square hd s x y
    rw [Matrix.one_mulVec] at ht
    change ⟪embed hd x,syn d (phi hd _ y)⟫ = conj ⟪embed hd y,syn d (phi hd _ x)⟫
    rw [inner_conj_symm,phi_square,FunLike.coe_smul,Pi.smul_apply,Pi.smul_apply,
      map_smul,map_smul,inner_smul_left,inner_smul_right,map_div₀,map_neg,map_one,map_ofNat]
    exact congrArg ((-1/4:ℂ) * ·) ht.symm
  have hh := symmetric_ext_scalar he (rotate_symm hr)
  change ⟪embed hd x,symbol hd R y⟫ = conj ⟪embed hd y,symbol hd R x⟫ at hh
  rwa [inner_conj_symm] at hh

#print axioms symmetric_symbol
end Flandrin.Graph
