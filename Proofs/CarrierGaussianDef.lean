module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

@[expose] public section

/-! The one-sided Gaussian transform with the positive oscillatory sign. -/

noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory

def gaussianH (h : ℝ → ℂ) (L : ℝ) (z : ℂ) : ℂ :=
  ((Real.sqrt (L/Real.pi):ℝ):ℂ) * ∫ y : ℝ,
    Complex.exp (-(L:ℂ)*(((y:ℂ)-z)^2 - 2*Complex.I*((y:ℂ)-z))) * h y

end Wigner.NegativeCorrection
