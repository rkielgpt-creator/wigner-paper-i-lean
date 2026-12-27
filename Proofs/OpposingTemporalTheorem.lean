module
public import OpposingTemporalControl

@[expose] public section

/-!
The temporal operator on the original energy variables. This formulation
uses smooth extensions, explicit finite derivative bounds, and explicit
smallness inequalities. The spatial and frequency enlargements are fixed.
The constants in the norm bounds are independent of L, p and ρ.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ c' d' z₀' z₁' μ M ε N F K B G V T R p L ρ : ℝ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}
    {h : Model μ ρ α γ φ}

theorem Model.Control.transverse
    (hc : h.Control a b c' d' z₀' z₁' R p M ε B F G (box c d z₀ z₁) (entry H))
    (hρ : 0 < ρ) (hT : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c' d', |du (dw φ) t w| ≤ T*ρ^2)
    (hs : M*T ≤ μ^2/2) : h.transverse a b R := by
  intro x hx w hw
  obtain ⟨hz,ht⟩ := hc.center x hx w hw
  have hd : |h.D x w| ≤ M := hc.zz w hw _ hz _ ht
  have hh : |h.H x w| ≤ T := by
    rw [Model.H,abs_div,abs_of_nonneg (sq_nonneg ρ),div_le_iff₀ (by positivity)]
    exact hT w hw _ ht
  rw [abs_mul]
  exact (mul_le_mul hd hh (abs_nonneg _) ((abs_nonneg _).trans hd)).trans hs

/-- The refined bound. With ρ = 1 one can take T to be the uniform
small C² bound on the perturbation. For a scaled perturbation one can
instead fix T and make the curvature bound M small. -/
theorem refined_physical
    (h : Model μ ρ α γ φ)
    (hp : Physical a b c d z₀ z₁ R N F L p ρ (temporalPhase α γ φ ρ) H)
    (hc : h.Control a b c' d' z₀' z₁' R p M ε B F G (box c d z₀ z₁) (entry H))
    (hV : 0 < V) (hb : h.coefficientBounds a b V R)
    (hB : 1 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) (hε : 0 ≤ ε) (he : M*ε < μ^2)
    (hT : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c' d', |du (dw φ) t w| ≤ T*ρ^2)
    (hs : M*T ≤ μ^2/2) (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤
      refinedCost a b c d z₀ z₁ R N F (inverseCost μ M ε) B (4*G)
        ((μ^2/2)/(8*V^2)) (ratioCost (μ^2/2) (8*V^2)) * √p * ‖f‖ :=
  h.refined hp (inverseCost.nonneg h.pos hM hε he) hB (by positivity) hV hb
    (hc.transverse hp.energyPos hT hs)
    (fun _ hx => ⟨_,_,_,_,hc.frame hM hε he hG hx⟩) f

/-- The unperturbed scaling regime ρ = 1, stated without a power of ρ
in the perturbation bound. -/
theorem refined_unit
    (h : Model μ 1 α γ φ)
    (hp : Physical a b c d z₀ z₁ R N F L p 1 (temporalPhase α γ φ 1) H)
    (hc : h.Control a b c' d' z₀' z₁' R p M ε B F G (box c d z₀ z₁) (entry H))
    (hV : 0 < V) (hb : h.coefficientBounds a b V R)
    (hB : 1 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hT : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c' d', |du (dw φ) t w| ≤ ε)
    (hs : M*ε ≤ μ^2/2) (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L 1 (temporalPhase α γ φ 1) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L 1 (temporalPhase α γ φ 1) H) f) ≤
      refinedCost a b c d z₀ z₁ R N F (inverseCost μ M ε) B (4*G)
        ((μ^2/2)/(8*V^2)) (ratioCost (μ^2/2) (8*V^2)) * √p * ‖f‖ :=
  refined_physical h hp hc hV hb hB hG hM hε
    (hs.trans_lt (half_lt_self (sq_pos_of_pos h.pos))) (by simpa using hT) hs f

#print axioms refined_physical
#print axioms refined_unit
end Flandrin.OpposingTemporal.Stationary
