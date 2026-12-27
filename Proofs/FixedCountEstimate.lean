module
public import FixedCountNormalized
public import FixedCountDyadicBand

@[expose] public section

/-! # Proposition 1.3 after the positive column scaling -/

noncomputable section
namespace Flandrin.FixedCount.Difference
open Set MeasureTheory Oscillator Real
open WignerPaperIFixedEuler.Augmented (rescaledCubic)

theorem normal_estimate :
    ∃ K : ℝ, ∀ (ρ : Type) [Fintype ρ] (m : ℕ)
      (T : Fin (m+1) → Fin (m+1) → Fin (m+1) → ℝ) (E : ρ → ℝ) (a : ρ → Vec (m+1))
      (ε U θ : Vec (m+1)), Normal T E a U → (∀ i, 0 < ε i) → (∀ i, ε i < U i) →
      ‖∫ y in cut ε U, scalar (rescaledCubic T) a E θ y‖ ≤
        exp (K * ((m:ℝ)+1) * log (2*((m:ℝ)+1))) := by
  obtain ⟨K,_,hband⟩ := dyadic_band.{0}
  exact ⟨K+7,normal_of_band hband⟩

#print axioms normal_estimate
end Flandrin.FixedCount.Difference
