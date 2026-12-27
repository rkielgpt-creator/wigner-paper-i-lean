module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! Truncated first moment of the Gaussian in the modulation parameter. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real Set MeasureTheory

def heightMoment (σ M y : ℝ) : ℝ :=
  (σ / √π) * ∫ l in Ioc (-(M/2)) (M/2), l * exp (-(σ^2)*(l-y)^2)

end Wigner.NegativeCorrection
