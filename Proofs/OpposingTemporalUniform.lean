module
public import OpposingTemporalCoefficients

@[expose] public section

/-!
Uniform version of the refined temporal bound. The constants come from
finite derivatives of explicit functions in the independent physical
variables. No derivative bound on a critical branch, critical value,
transformed amplitude, or oscillatory integral occurs in the hypotheses.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ c' d' z₀' z₁' μ M ε N D C B G T R p L ρ : ℝ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

theorem Model.coefficient_estimate (h : Model μ ρ α γ φ) (hd : 0 ≤ D)
    (hb : ∀ x ∈ band R, ∀ w ∈ [[a,b]], graphBounds α γ φ ρ D (h.z x w) w) :
    h.coefficientBounds a b (graphConstant μ D) R := by
  intro x hx w hw
  obtain ⟨he,_,ha,hc,hd',hE,hh⟩ := hb x hx w hw
  have ha' : smooth (atA α) := (smooth_deriv h.smoothA).comp contDiff_fst
  have hc' : smooth (atA γ) := (smooth_deriv h.smoothC).comp contDiff_fst
  exact ⟨h.along_estimate hd he ha' ha,h.along_estimate hd he hc' hc,
    h.along_estimate hd he h.atD_smooth hd',h.along_estimate hd he h.atE_smooth hE,
    h.along_estimate hd he h.atH_smooth hh⟩

def uniformCost (a b c d z₀ z₁ R N C μ M ε B G D : ℝ) :=
  rawCost a b c d z₀ z₁ R N C μ M ε B G (graphConstant μ D) (graphConstant μ D)

theorem refined_uniform
    (h : Model μ ρ α γ φ)
    (hp : Physical a b c d z₀ z₁ R N C L p ρ (temporalPhase α γ φ ρ) H)
    (hr : Raw h a b c' d' z₀' z₁' R p M ε B C G (box c d z₀ z₁) (entry H))
    (hd : 0 ≤ D)
    (hb : ∀ z ∈ Icc z₀' z₁', ∀ w ∈ [[a,b]], graphBounds α γ φ ρ D z w)
    (hB : 1 ≤ B) (hG : 0 ≤ G) (hM : 0 ≤ M) (hε : 0 ≤ ε) (he : M*ε < μ^2)
    (hT : ∀ w ∈ [[a,b]], ∀ t ∈ Icc c' d', |du (dw φ) t w| ≤ T*ρ^2)
    (hs : M*T ≤ μ^2/2) (f : energy a b) :
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤
      uniformCost a b c d z₀ z₁ R N C μ M ε B G D * √p * ‖f‖ := by
  have h₀ := graphConstant.one_le h.pos hd
  have hu (x : ℝ) (hx : x ∈ band R) (w : ℝ) (hw : w ∈ [[a,b]]) :
      graphBounds α γ φ ρ D (h.z x w) w :=
    hb _ (hr.center x hx w hw).1 _ hw
  exact refined_ordinary h hp hr h₀ (fun x hx w hw => h.speed_estimate hd (hu x hx w hw))
    (zero_lt_one.trans_le h₀) (h.coefficient_estimate hd hu) hB hG hM hε he hT hs f

#print axioms refined_uniform
end Flandrin.OpposingTemporal.Stationary
