module
public import OpposingTemporalCenteredJets

@[expose] public section

/-!
The full stationary estimate now uses only ordinary physical derivatives
and the velocity and acceleration of the canonical branch. No translated
or residual phase derivatives are assumed.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ c' d' z₀' z₁' μ M ε N C B G V T R p L ρ Y : ℝ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    {Θ : ℝ → ℝ → ℝ → ℝ} {h : Model μ ρ α γ φ}

theorem Physical.increase (hp : Physical a b c d z₀ z₁ R N C L p ρ Θ H)
    {D : ℝ} (hC : C ≤ D) : Physical a b c d z₀ z₁ R N D L p ρ Θ H := by
  refine { hp with amp := hp.amp.trans hC, derivatives := ?_ }
  intro w hw z hz
  obtain ⟨U,V,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := hp.derivatives w hw z hz
  refine ⟨U,V,h₁,h₂,h₃,h₄,h₅,h₆,h₇,fun t ht => ?_⟩
  obtain ⟨hA,hU,hV⟩ := h₈ t ht
  exact ⟨hA.trans hC,hU.trans (mul_le_mul_of_nonneg_right hC (zero_le_one.trans hp.scale)),
    hV.trans (mul_le_mul_of_nonneg_right hC (sq_nonneg p))⟩

structure Raw (h : Model μ ρ α γ φ) (a b c d z₀ z₁ R p M ε B C G : ℝ)
    (S : Set Plane) (F : Family) : Prop where
  enlargement : S ⊆ box c d z₀ z₁
  center : ∀ x ∈ band R, ∀ w ∈ [[a,b]], h.center x w ∈ box c d z₀ z₁
  zz : ∀ w ∈ [[a,b]], ∀ z ∈ Icc z₀ z₁, ∀ t ∈ Icc c d, |curvature α γ ρ z t w| ≤ M
  tt : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c d, |du (du φ) t w| ≤ ε
  smooth : SmoothFamily F
  support : tsupport (Function.uncurry F) ⊆ Ioo a b ×ˢ S
  grad : ∀ x ∈ band R, ∀ w ∈ [[a,b]], regular S B 8 (physical α γ φ ρ x w)
  amp : ∀ w ∈ [[a,b]], Ordinary S p w 8 C F
  phase : ∀ x ∈ band R, ∀ w ∈ [[a,b]], Ordinary (box c d z₀ z₁) 1 w 8 G (rawPhase α γ φ ρ x)

theorem Raw.control {S : Set Plane} {F : Family}
    (hr : Raw h a b c d z₀ z₁ R p M ε B C G S F)
    (hC : 0 ≤ C) (hp : 1 ≤ p) (hR : 1 ≤ R) (hG : 0 ≤ G)
    (hY : 1 ≤ Y) (hy : ∀ x ∈ band R, ∀ w ∈ [[a,b]], speed Y (h.center x) w) :
    h.Control a b c d z₀ z₁ R p M ε B (2*Y^2*C) (4*Y^2*G) S F := by
  have ha (x : ℝ) (hx : x ∈ band R) (w : ℝ) (hw : w ∈ [[a,b]]) :=
    (hr.amp w hw).jets hr.smooth (h.center_smooth x) hC hp hY (hy x hx w hw)
  have hd (x : ℝ) (hx : x ∈ band R) (w : ℝ) (hw : w ∈ [[a,b]]) :=
    (hr.phase x hx w hw).residual (h.raw_smooth x) (h.center_smooth x) hG hY (hy x hx w hw)
      (hr.center x hx w hw)
  have hx₀ : (0:ℝ) ∈ band R := abs_le.mp (by rw [abs_zero]; linarith)
  refine ⟨hr.enlargement,hr.center,hr.zz,hr.tt,hr.smooth,hr.support,hr.grad,
    fun w hw => (ha 0 hx₀ w hw).1,fun x hx w hw => (ha x hx w hw).2.1,
    fun x hx w hw => (ha x hx w hw).2.2,?_,?_⟩
  · intro x hx w hw
    rw [h.residual_eq]
    exact (hd x hx w hw).1
  · intro x hx w hw
    rw [h.residual_eq]
    exact (hd x hx w hw).2

def rawCost (a b c d z₀ z₁ R N C μ M ε B G Y V : ℝ) :=
  refinedCost a b c d z₀ z₁ R N (2*Y^2*C) (inverseCost μ M ε) B (4*(4*Y^2*G))
    ((μ^2/2)/(8*V^2)) (ratioCost (μ^2/2) (8*V^2))

theorem refined_ordinary
    (h : Model μ ρ α γ φ)
    (hp : Physical a b c d z₀ z₁ R N C L p ρ (temporalPhase α γ φ ρ) H)
    (hr : Raw h a b c' d' z₀' z₁' R p M ε B C G (box c d z₀ z₁) (entry H))
    (hY : 1 ≤ Y) (hy : ∀ x ∈ band R, ∀ w ∈ [[a,b]], speed Y (h.center x) w)
    (hV : 0 < V) (hb : h.coefficientBounds a b V R)
    (hB : 1 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) (hε : 0 ≤ ε) (he : M*ε < μ^2)
    (hT : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c' d', |du (dw φ) t w| ≤ T*ρ^2)
    (hs : M*T ≤ μ^2/2) (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤
      rawCost a b c d z₀ z₁ R N C μ M ε B G Y V * √p * ‖f‖ := by
  have hh : C ≤ 2*Y^2*C :=
    le_mul_of_one_le_left hp.amp (by nlinarith only [one_le_pow₀ hY (n:=2)])
  exact refined_physical h (hp.increase hh)
    (hr.control hp.amp hp.scale hp.frequency hG hY hy) hV hb hB (by positivity) hM hε he hT hs f

#print axioms refined_ordinary
end Flandrin.OpposingTemporal.Stationary
