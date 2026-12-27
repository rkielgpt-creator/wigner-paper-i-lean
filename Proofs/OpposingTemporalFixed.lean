module
public import OpposingTemporalPhaseCompact

@[expose] public section

/-!
At a fixed smooth phase the constant in the refined estimate is chosen
before the scale, the amplitude, and the input vector. Only bounds on
the original physical amplitude and its derivatives are required.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R ρ : ℝ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem temporal_fixed
    (hr : Rectangle a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R ρ α γ φ)
    (N C : ℝ) :
    ∃ K, ∀ (p L : ℝ) (H : ℝ → ℝ → ℝ → ℂ),
    Physical a b c d z₀ z₁ R N C L p ρ (temporalPhase α γ φ ρ) H →
    SmoothFamily (entry H) →
    tsupport (Function.uncurry (entry H)) ⊆ Ioo a b ×ˢ box c d z₀ z₁ →
    (∀ w ∈ [[a,b]], Ordinary (box c d z₀ z₁) p w 8 C (entry H)) →
    ∀ f : energy a b,
    MemLp (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) 2 ∧
    ltwo (applyKernel (original z₀ z₁ L ρ (temporalPhase α γ φ ρ) H) f) ≤ K * √p * ‖f‖ := by
  obtain ⟨B,hB,hg⟩ := hr.model.regular_exists (box.compact c d z₀ z₁) R a b 8
  obtain ⟨G,hG,hF⟩ := hr.model.raw_parametric.ordinary R a b (box.compact c' d' z₀' z₁') 8
  exact temporal_fixed_graph hr N C hB (zero_le_one.trans hG) hg hF

#print axioms temporal_fixed
end Flandrin.OpposingTemporal.Stationary
