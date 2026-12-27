module
public import OpposingTemporalCritical

@[expose] public section

/-!
The critical equations in the variables (z,U) imply the three linear
relations used in the mixed derivative estimate. Ordinary derivatives of
the coefficient functions and the two spatial coordinates of the branch
are all that is needed here. No derivatives of a quotient are postulated.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped Interval
attribute [local instance] Measure.Subtype.measureSpace

def du (φ : ℝ → ℝ → ℝ) (t w : ℝ) := deriv (fun s => φ s w) t
def dw (φ : ℝ → ℝ → ℝ) (t w : ℝ) := deriv (φ t) w

def system (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ w : ℝ) (z t q : ℝ → ℝ) :=
  (∀ x, 1 - deriv α (z x)*t x - deriv γ (z x)*ρ^2*w = 0) ∧
  (∀ x, -α (z x) + du φ (t x) w = x) ∧
  (∀ x, -γ (z x)*ρ^2 + dw φ (t x) w = q x)

def coefficients (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ w z t A C D E H : ℝ) :=
  HasDerivAt α A z ∧ HasDerivAt γ C z ∧
  DifferentiableAt ℝ (deriv α) z ∧ DifferentiableAt ℝ (deriv γ) z ∧
  D = deriv (deriv α) z * t + deriv (deriv γ) z * ρ^2 * w ∧
  HasDerivAt (fun s => du φ s w) E t ∧
  HasDerivAt (fun s => dw φ s w) (H * ρ^2) t

variable {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {ρ w z t A C D E H x : ℝ}

theorem system.differentiate {z t q : ℝ → ℝ} {J : ℝ}
    (hs : system α γ φ ρ w z t q) (hz : DifferentiableAt ℝ z x) (ht : DifferentiableAt ℝ t x)
    (hc : coefficients α γ φ ρ w (z x) (t x) A C D E H) (hq : HasDerivAt q J x) :
    ∃ Z U : ℝ, -D*Z-A*U = 0 ∧ -A*Z+E*U = 1 ∧ J = -C*ρ^2*Z + H*ρ^2*U := by
  obtain ⟨h₀,h₁,h₂⟩ := hs
  obtain ⟨ha,hc,ha',hc',hd,he,hh⟩ := hc
  have h₀' := (((ha'.hasDerivAt.comp x hz.hasDerivAt).fun_mul ht.hasDerivAt).const_sub 1).sub
    (((hc'.hasDerivAt.comp x hz.hasDerivAt).mul_const (ρ^2)).mul_const w)
  have h₁' := (ha.comp x hz.hasDerivAt).neg.add (he.comp x ht.hasDerivAt)
  have h₂' := ((hc.comp x hz.hasDerivAt).neg.mul_const (ρ^2)).add (hh.comp x ht.hasDerivAt)
  have e₀ := HasDerivAt.unique h₀' (show HasDerivAt
    (fun s => 1-deriv α (z s)*t s-deriv γ (z s)*ρ^2*w) 0 x by
      rw [show (fun s => 1-deriv α (z s)*t s-deriv γ (z s)*ρ^2*w) = fun _ => 0 from funext h₀]
      exact hasDerivAt_const _ _)
  have e₁ := HasDerivAt.unique h₁' (show HasDerivAt
    (fun s => -α (z s)+du φ (t s) w) 1 x by
      rw [show (fun s => -α (z s)+du φ (t s) w) = fun s => s from funext h₁]
      exact hasDerivAt_id' _)
  have e₂ := HasDerivAt.unique h₂' (show HasDerivAt
    (fun s => -γ (z s)*ρ^2+dw φ (t s) w) J x by
      rw [show (fun s => -γ (z s)*ρ^2+dw φ (t s) w) = q from funext h₂]
      exact hq)
  refine ⟨deriv z x,deriv t x,?_,?_,?_⟩
  · simp only [Function.comp_apply,ha.deriv] at e₀
    rw [hd]
    linarith only [e₀]
  · linarith only [e₁]
  · linarith only [e₂]

end Flandrin.OpposingTemporal.Stationary
