module
public import OpposingTemporalPhysicalHessian

@[expose] public section

/-!
Finite physical derivative controls on an enlargement imply all the
moving-frame conditions. Only derivatives of the original amplitude and
phase along translations enter the controls. In particular support and
quadratic vanishing of the transported functions are derived here.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

theorem inside_of_tsupport {a b : ℝ} {S : Set Plane} {F : Family}
    (h : tsupport (Function.uncurry F) ⊆ Ioo a b ×ˢ S) : inside a b S F :=
  fun w z hz => h (subset_tsupport _ (show (w,z) ∈ Function.support (Function.uncurry F) from hz))

theorem quadratic.subset {S T : Set Plane} {Q : Scalar} {y : Plane} {D : ℝ}
    (h : quadratic T y D Q) (hs : S ⊆ T) : quadratic S y D Q :=
  ⟨fun z hz => h.1 z (hs hz),fun i z hz => h.2 i z (hs hz)⟩

namespace Model
variable {μ ρ : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

def flow (h : Model μ ρ α γ φ) (x : ℝ) (F : Family) := travel (h.center x) F
def flow₂ (h : Model μ ρ α γ φ) (x : ℝ) (F : Family) := h.flow x (h.flow x F)

structure Control (h : Model μ ρ α γ φ) (a b c d z₀ z₁ R p M ε B C G : ℝ)
    (S : Set Plane) (F : Family) : Prop where
  enlargement : S ⊆ box c d z₀ z₁
  center : ∀ x ∈ band R, ∀ w ∈ [[a,b]], h.center x w ∈ box c d z₀ z₁
  zz : ∀ w ∈ [[a,b]], ∀ z ∈ Icc z₀ z₁, ∀ t ∈ Icc c d, |curvature α γ ρ z t w| ≤ M
  tt : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c d, |du (du φ) t w| ≤ ε
  smooth : SmoothFamily F
  support : tsupport (Function.uncurry F) ⊆ Ioo a b ×ˢ S
  grad : ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular S B 8 (physical α γ φ ρ x w)
  amp : ∀ w ∈ [[a,b]], Jet S p 8 C (F w)
  amp₁ : ∀ x ∈ band R, ∀ w ∈ [[a,b]], Jet S p 8 (C*p) (h.flow x F w)
  amp₂ : ∀ x ∈ band R, ∀ w ∈ [[a,b]], Jet S p 8 (C*p^2) (h.flow₂ x F w)
  phase₁ : ∀ x ∈ band R, ∀ w ∈ [[a,b]],
    Jet (box c d z₀ z₁) 1 8 G (h.flow x (h.residual x) w)
  phase₂ : ∀ x ∈ band R, ∀ w ∈ [[a,b]],
    Jet (box c d z₀ z₁) 1 8 G (h.flow₂ x (h.residual x) w)

variable {h : Model μ ρ α γ φ} {a b c d z₀ z₁ R p M ε B C G x : ℝ}
    {S : Set Plane} {F : Family}

theorem Control.frame (hc : h.Control a b c d z₀ z₁ R p M ε B C G S F)
    (hM : 0 ≤ M) (hε : 0 ≤ ε) (hsmall : M*ε < μ^2) (hG : 0 ≤ G) (hx : x ∈ band R) :
    Frame a b S p (inverseCost μ M ε) B C (4*G) (physical α γ φ ρ x) F
      (h.center x) (h.phaseValue x) (h.flow x F) (h.flow₂ x F)
      (h.flow x (h.residual x)) (h.flow₂ x (h.residual x)) := by
  have hy := h.center_smooth x
  have hp := h.residual_smooth x
  have hu := travel.smooth hc.smooth hy
  have hv := travel.smooth hu hy
  have hq := travel.smooth hp hy
  have hr := travel.smooth hq hy
  have hs := (travel.support (h.center x) F).trans hc.support
  have hs' := (travel.support (h.center x) (h.flow x F)).trans hs
  refine ⟨hy.continuous,(h.value_smooth x).continuous,(h.physical_smooth x).continuous,
    hc.smooth.continuous,hu.continuous,hv.continuous,hq.continuous,hr.continuous,
    travel.deriv hc.smooth hy,travel.deriv hu hy,travel.deriv hp hy,travel.deriv hq hy,
    inside_of_tsupport hc.support,inside_of_tsupport hs,inside_of_tsupport hs',?_⟩
  intro w hw
  have ht : Convex ℝ (box c d z₀ z₁) := (convex_Icc _ _).prod (convex_Icc _ _)
  have h₁ := (h.residual_vanishes x).travel hp hy
  have h₂ := h₁.travel hq hy
  have hg : G ≤ 4*G := by linarith
  have hcenter := hc.center x hx w hw
  exact ⟨hc.grad x hx w hw,
    h.growth hc.enlargement hM hε hsmall (hc.zz w hw) (hc.tt w hw) hcenter,
    hc.amp w hw,hc.amp₁ x hx w hw,hc.amp₂ x hx w hw,
    (hc.phase₁ x hx w hw).increase zero_le_one hc.enlargement hg,
    (hc.phase₂ x hx w hw).increase zero_le_one hc.enlargement hg,
    (quadratic_of_vanishing ht hcenter hG (hc.phase₁ x hx w hw)
      (h₁.1 w) (fun i => h₁.2 i w)).subset hc.enlargement,
    (quadratic_of_vanishing ht hcenter hG (hc.phase₂ x hx w hw)
      (h₂.1 w) (fun i => h₂.2 i w)).subset hc.enlargement⟩

end Model
end Flandrin.OpposingTemporal.Stationary
