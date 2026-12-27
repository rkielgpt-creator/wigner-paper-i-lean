module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Order

@[expose] public section

/-!
# Positive square roots and whitening in the plane

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 11-17 at e006c634.

Transport the positive matrix square root through an orthonormal basis.
Uniqueness makes the result independent of the chosen basis. Strict positivity
of the quadratic form guarantees that the square root can be inverted.
-/

noncomputable section
namespace Wigner.Walk

open scoped MatrixOrder in
/-- Every positive real endomorphism of the plane has a unique positive square root. -/
theorem existsUnique_positive_root (C : Module.End ℝ ℂ) (hC : C.IsPositive) :
    ∃! S : Module.End ℝ ℂ, S.IsPositive ∧ S ^ 2 = C := by
  let b := Complex.orthonormalBasisOneI
  let M := (LinearMap.toMatrixOrthonormal b).toAlgEquiv
  have hM (A : Module.End ℝ ℂ) : 0 ≤ M A ↔ A.IsPositive :=
    Matrix.nonneg_iff_posSemidef.trans (LinearMap.posSemidef_toMatrix_iff b)
  refine ⟨M.symm (CFC.sqrt (M C)), ⟨?_, ?_⟩, ?_⟩
  · rw [← hM, M.apply_symm_apply]
    exact CFC.sqrt_nonneg _
  · apply M.injective
    rw [map_pow, M.apply_symm_apply, CFC.sq_sqrt _ ((hM C).mpr hC)]
  · rintro T ⟨hT, hsq⟩
    apply M.injective
    rw [M.apply_symm_apply]
    exact (CFC.sqrt_unique (by rw [← sq, ← map_pow, hsq]) ((hM T).mpr hT)).symm

/-- For positive definite covariance, the inverse positive square root whitens it. -/
theorem exists_positive_whitening (C : Module.End ℝ ℂ) (hs : C.IsSymmetric)
    (hpos : ∀ x : ℂ, x ≠ 0 → 0 < inner ℝ (C x) x) :
    ∃ L : ℂ ≃ₗ[ℝ] ℂ, L.toLinearMap.IsPositive ∧ L.symm.toLinearMap ^ 2 = C ∧
      L.toLinearMap * C * LinearMap.adjoint L.toLinearMap = 1 := by
  have hC : C.IsPositive := by
    refine (LinearMap.isPositive_iff _).mpr ⟨hs, fun x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · exact (hpos x hx).le
  obtain ⟨S, ⟨hS, hsq⟩, _⟩ := existsUnique_positive_root C hC
  have hinj : Function.Injective S := by
    refine (injective_iff_map_eq_zero S).mpr fun x hx => ?_
    by_contra hne
    apply (hpos x hne).ne'
    rw [← hsq, sq, mul_apply_eq_comp, hx, map_zero, inner_zero_left]
  let E := LinearEquiv.ofBijective S ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  have hL : E.symm.toLinearMap.IsPositive := LinearEquiv.isPositive_symm_iff.mpr hS
  refine ⟨E.symm, hL, hsq, ?_⟩
  have hE : E.toLinearMap ^ 2 = C := hsq
  rw [hL.adjoint_eq, ← hE, sq]
  ext x
  simp

#print axioms existsUnique_positive_root
#print axioms exists_positive_whitening

end Wigner.Walk
