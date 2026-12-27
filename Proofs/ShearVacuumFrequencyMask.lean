module
public import ShearVacuumAngularFourier
public import ShearVacuumMultiplication

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open Complex MeasureTheory InverseCutoff Graph Filter
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ}

namespace Cutoff
variable (w : Cutoff d)

/-- The operator obtained by transposition after symplectic rotation
is the angular Fourier multiplier with the rescaled symbol. -/
theorem transformed_position (ε : ℝ) (f : PhysicalH d) :
    ∀ᵐ ξ ∂volume, forward d (transform d ε w.position f) ξ =
      (w.fn (√(paperB ε) • ξ):ℂ) * forward d f ξ := by
  let A := dilation d ε
  let u := quarterTurn d (star f)
  let v := quarterTurn d (star (transform d ε w.position f))
  have hv : spatialVec A v = w.position (spatialVec A u) := by
    change turn d ε (star (reverse (turn d ε) w.position f)) =
      w.position (turn d ε (star f))
    rw [reverse_apply,star_star,LinearIsometryEquiv.apply_symm_apply,w.position_adjoint]
  have he : ∀ᵐ x ∂volume, v (A x) = (w.fn x:ℂ) * u (A x) := by
    filter_upwards [spatialVec_ae A v,spatialVec_ae A u,
      w.position_ae (spatialVec A u)] with x h₁ h₂ h₃
    rw [hv,h₃,h₂] at h₁
    unfold rawSpatial at h₁
    apply mul_left_cancel₀ (show (Real.sqrt (jacSpace A):ℂ) ≠ 0 by
      exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (jacSpace_pos A)).ne')
    rw [← h₁]
    ring
  filter_upwards [(spatial_nonsingular A.symm).ae he,Lp.coeFn_star v,Lp.coeFn_star u]
      with ξ hξ hv' hu'
  rw [LinearEquiv.apply_symm_apply] at hξ
  change (star v : PhysicalH d) ξ = (w.fn (A.symm ξ):ℂ) * (star u : PhysicalH d) ξ
  rw [hv',hu']
  change conj (v ξ) = (w.fn (A.symm ξ):ℂ) * conj (u ξ)
  rw [hξ,map_mul,Complex.conj_ofReal]

theorem transformed_norm (ε : ℝ) :
    ‖transform d ε w.position‖ ≤ 1 :=
  by rw [LinearIsometry.norm_map]; exact w.position_norm

end Cutoff
#print axioms Cutoff.transformed_position
#print axioms Cutoff.transformed_norm
end Flandrin.OpposingGlobal.Swap
