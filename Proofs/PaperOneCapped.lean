module
public import PaperOneOpposingReduction
public import OpposingCappedQuadrant

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open scoped Real ContDiff

/-- Only the detunings with 2^k ≤ R and η ≤ D are needed, for any
sufficiently small positive D. On high rows retain only qη ≤ H.
The fixed cap H is chosen before shrinking D or the tube support. -/
theorem upper_from_capped {ε : ℝ} (hε : 0 < ε)
    (hCap : ∀ n j : ℕ, j ≤ 2 →
      ∃ l L E₀ E₁ C₁ C₀ ρ η H D₀ δ₀ : ℝ,
        0 < l ∧ l ≤ 1/2 ∧ 64*Real.sqrt (shearB ε) ≤ L*l ∧
        0 < E₀ ∧ E₀ < E₁ ∧ C₁ < C₀ ∧ 0 ≤ ρ ∧ ρ ≤ 1/4 ∧
        ρ ≤ separatedSlopeLowerDot l/2 ∧ 0 < η ∧ 0 < H ∧ 0 < D₀ ∧ 0 < δ₀ ∧
      ∀ D : ℝ, 0 < D → D ≤ D₀ → D ≤ H/2 →
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ∃ N K : ℕ, RetainedScales n R N K ∧ ∀ T : PhysOp 4,
          RetainedSubsetRealization ε L R l j χ n (liveDetunings R D K) (Finset.Ioc n N)
            (cappedBands (liveDetunings R D K) H)
            (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ η) T →
          ‖retainedIntegral (retainedAction ε R hR j χ) (retainedLow R l) + T‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  exact upper_from_positive_quadrant hε (quadrant_from_capped hε hCap)

#check upper_from_capped
#print axioms upper_from_capped
end Flandrin.InverseCutoff
