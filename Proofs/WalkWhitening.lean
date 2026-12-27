module
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

/-!
# Orthogonality of the change between whitened coordinates

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 15-17 at e006c634.
-/

noncomputable section
namespace Wigner.Walk

private lemma adjoint_mul (S T : Module.End ℝ ℂ) :
    LinearMap.adjoint (S * T) = LinearMap.adjoint T * LinearMap.adjoint S :=
  LinearMap.adjoint_comp S T

/-- If `L` whitens `C` and `R` whitens the covariance transported by `A`, the
two resulting coordinates differ by an orthogonal map. -/
theorem whitening_orthogonal (L R A : ℂ ≃ₗ[ℝ] ℂ) (C : Module.End ℝ ℂ)
    (hL : L.toLinearMap * C * LinearMap.adjoint L.toLinearMap = 1)
    (hR : R.toLinearMap * (A.toLinearMap * C * LinearMap.adjoint A.toLinearMap) *
      LinearMap.adjoint R.toLinearMap = 1) :
    ∃ e : ℂ ≃ₗᵢ[ℝ] ℂ, ∀ z, e (L z) = R (A z) := by
  let T := L.symm.trans (A.trans R)
  have hTL : T.toLinearMap * L.toLinearMap = R.toLinearMap * A.toLinearMap := by
    ext z
    simp [T]
  have hT : T.toLinearMap * LinearMap.adjoint T.toLinearMap = 1 := by
    calc
      _ = T.toLinearMap * (L.toLinearMap * C * LinearMap.adjoint L.toLinearMap) *
          LinearMap.adjoint T.toLinearMap := by rw [hL, mul_one]
      _ = (T.toLinearMap * L.toLinearMap) * C *
          LinearMap.adjoint (T.toLinearMap * L.toLinearMap) := by
        rw [adjoint_mul]
        simp only [mul_assoc]
      _ = 1 := by
        rw [hTL, adjoint_mul]
        simpa only [mul_assoc] using hR
  have hinv (z : ℂ) : LinearMap.adjoint T.toLinearMap (T.toLinearMap z) = z :=
    T.injective (DFunLike.congr_fun hT (T z))
  refine ⟨T.isometryOfInner ?_, ?_⟩
  · intro x y
    change inner ℝ (T.toLinearMap x) (T.toLinearMap y) = _
    rw [← LinearMap.adjoint_inner_right, hinv]
  · intro z
    exact DFunLike.congr_fun hTL z

#print axioms whitening_orthogonal

end Wigner.Walk
