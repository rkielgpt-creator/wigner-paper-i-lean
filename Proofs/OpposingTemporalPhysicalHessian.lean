module
public import OpposingTemporalCriticalGradient

@[expose] public section

/-!
Explicit Hessian bounds for the temporal model on a physical rectangle.
These bounds replace the global inverse-Lipschitz estimate on the gradient
that enters the stationary estimate.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff

namespace Model

variable {μ ρ c d z₀ z₁ M ε w : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem hessian (h : Model μ ρ α γ φ)
    (hc : ∀ z ∈ Icc z₀ z₁, ∀ t ∈ Icc c d, |curvature α γ ρ z t w| ≤ M)
    (he : ∀ t ∈ Icc c d, |du (du φ) t w| ≤ ε) (x : ℝ) :
    Hessian c d z₀ z₁ μ M ε (physical α γ φ ρ x w) := by
  intro z hz t ht
  simp only [h.first_grad,h.second_grad]
  have ha := (h.smoothA.differentiable (by simp) z).hasDerivAt
  have hd := ((smooth_deriv h.smoothA).differentiable (by simp) z).hasDerivAt
  have hg := ((smooth_deriv h.smoothC).differentiable (by simp) z).hasDerivAt
  have h₁ := ((hd.mul_const t).const_sub 1).sub ((hg.mul_const (ρ^2)).mul_const w)
  have h₂ := (ha.neg.add_const (du φ t w)).sub_const x
  have h₃ := (((hasDerivAt_id' t).const_mul (deriv α z)).const_sub 1).sub_const
    (deriv γ z*ρ^2*w)
  have h₄ := (((h.smoothF.left.slice t w).1).const_add (-α z)).sub_const x
  refine ⟨h₁.differentiableAt,h₂.differentiableAt,h₃.differentiableAt,h₄.differentiableAt,?_⟩
  change HasDerivAt (fun u => 1-deriv α u*t-deriv γ u*ρ^2*w) _ z at h₁
  change HasDerivAt (fun u => -α u + du φ t w - x) _ z at h₂
  rw [h₁.deriv,h₂.deriv,h₃.deriv,h₄.deriv,mul_one,abs_neg]
  rw [show -(deriv (deriv α) z*t)-deriv (deriv γ) z*ρ^2*w =
    -curvature α γ ρ z t w by unfold curvature; ring,abs_neg]
  have hm := (h.slopeA z).trans (le_abs_self _)
  exact ⟨hc z hz t ht,hm,by simpa using hm,he t ht⟩

theorem growth (h : Model μ ρ α γ φ) {S : Set Plane}
    (hS : S ⊆ box c d z₀ z₁) (hM : 0 ≤ M) (hε : 0 ≤ ε) (hsmall : M*ε < μ^2)
    (hc : ∀ z ∈ Icc z₀ z₁, ∀ t ∈ Icc c d, |curvature α γ ρ z t w| ≤ M)
    (he : ∀ t ∈ Icc c d, |du (du φ) t w| ≤ ε)
    {x : ℝ} (hy : h.center x w ∈ box c d z₀ z₁) :
    ∀ z ∈ S, ‖z-h.center x w‖ ≤ inverseCost μ M ε * size (physical α γ φ ρ x w) z := by
  intro z hz
  have hb := (h.hessian hc he x).separates h.pos hM hε hsmall z (hS hz) _ hy
  simpa only [h.critical,sub_zero,size] using hb

end Model
end Flandrin.OpposingTemporal.Stationary
