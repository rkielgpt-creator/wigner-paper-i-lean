module
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

/-! The unnormalized oscillatory Gaussian transform in Lemma 3.3. -/
noncomputable section
namespace Wigner.NegativeCorrection
open MeasureTheory

def rawH (h : ℝ → ℂ) (L : ℝ) (z : ℂ) : ℂ :=
  ∫ y : ℝ, Complex.exp (-(L:ℂ)*(((y:ℂ)-z)^2 - 2*Complex.I*((y:ℂ)-z))) * h y

#print axioms rawH
end Wigner.NegativeCorrection
