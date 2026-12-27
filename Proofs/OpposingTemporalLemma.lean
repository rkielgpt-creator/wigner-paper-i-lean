module
public import OpposingTemporalInputs

@[expose] public section

/-!
Quantitative Lemma 6.2 on smooth extensions. The two constants are
chosen before any parameters, coefficients, amplitudes or inputs. The
hypotheses are finite physical derivative bounds, the explicit Hessian and
mixed smallness tests, and a fixed enlarged rectangle.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

structure PhaseBounds (a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R N B G D ρ : ℝ)
    (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) : Prop where
  geometry : Rectangle a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R ρ α γ φ
  frequency : 1 ≤ R
  second : 0 ≤ N
  gradient : 1 ≤ B
  phase : 0 ≤ G
  coefficients : 1 ≤ D
  output : outputBounds α φ a b c d z₀ z₁ R N
  spatial : ∀ x ∈ band R, ∀ w ∈ [[a,b]],
    regular (box c d z₀ z₁) B 8 (physical α γ φ ρ x w)
  derivatives : ∀ x ∈ band R, ∀ w ∈ [[a,b]],
    Ordinary (box c' d' z₀' z₁') 1 w 8 G (rawPhase α γ φ ρ x)
  scalar : ∀ z ∈ Icc z₀' z₁', ∀ t ∈ Icc c' d', ∀ w ∈ [[a,b]], Coefficients α γ φ ρ D z t w

theorem temporal (a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R N C B G D : ℝ) :
    ∃ K J, ∀ (ρ p L : ℝ) (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (H : ℝ → ℝ → ℝ → ℂ),
      PhaseBounds a b c d z₀ z₁ c' d' z₀' z₁' μ M ε T R N B G D ρ α γ φ →
      Packet a b c d z₀ z₁ C L p ρ H →
      estimates a b z₀ z₁ L p ρ K J (temporalPhase α γ φ ρ) H := by
  refine ⟨roughCost a b c d z₀ z₁ R N C μ M ε B,
    uniformCost a b c d z₀ z₁ R N C μ M ε B G (coefficientCost μ D),?_⟩
  intro ρ p L α γ φ H hf hp
  refine both_uniform hf.geometry hp hf.frequency hf.second hf.output hf.gradient hf.phase
    (coefficientCost.nonneg μ hf.coefficients) ?_ hf.spatial hf.derivatives
  intro z hz w hw
  exact Coefficients.graph hf.geometry.model hp.energyPos hp.energyLe hf.coefficients
    (hf.scalar z hz _ (hf.geometry.large.energy z hz w hw) w hw)

#print axioms temporal
end Flandrin.OpposingTemporal.Stationary
