module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! The explicit subgraph integral in Lemma 3.4. Taking M to be zero
recovers the diagonal with center l. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory Real Set

/-- The integral over the open subgraph of the explicit cross density. -/
def pairingG (f : ℝ → ℝ) (σ M x l : ℝ) : ℂ :=
  ∫ q : ℝ, ∫ p in Iio (f q),
    (π:ℂ)⁻¹ * (exp (-((q-x)^2/σ^2) - σ^2*(p-l)^2) : ℂ) *
      Complex.exp (2 * Complex.I * M * ((q-x:ℝ):ℂ))

end Wigner.NegativeCorrection
