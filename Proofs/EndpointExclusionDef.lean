module
public import UnboundedForward

@[expose] public section

/-! The finite left endpoint obstruction with an explicit supporting
bound, in the form required by the weighted local argument. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Set MeasureTheory

def FiniteLeftEndpointExclusion : Prop :=
  ∀ (D : Set ℝ) (f : ℝ → ℝ) (a L A B : ℝ), IsOpen D → ContinuousOn f D →
    Measurable f → 0 < L → 0 ≤ A → 0 ≤ B →
    (∀ y, y < a → y ∉ D) → Ioc a (a+2*L) ⊆ D →
    (∀ y ∈ D, -B-A*|y-a| ≤ f y) → ∀ k : ℕ,
      ¬ IndexLE (complementRegionForm {z : ℂ | z.re ∈ D ∧ f z.re ≤ z.im}) k

end Wigner.NegativeCorrection
