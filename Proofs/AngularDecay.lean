module
public import StripMinorant

@[expose] public section

/-! Physical angular averages in the convention of the planar strip comparison. -/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Wigner.Fock

/-- Average of line multipliers pulled back along the physical projections. -/
def ridgeAverage (w : ℝ × ℝ → ℂ) (z : ℂ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π, w (t, lineProjection t z)

/-- Angular coefficient of a planar symbol, with the negative Fourier sign. -/
def angularCoeff (f : ℂ → ℂ) (ρ : ℝ) (j : ℤ) : ℂ :=
  (2 * (π : ℂ))⁻¹ * ∫ t in Ioo (-π) π,
    Complex.exp (-(j : ℂ) * t * Complex.I) * f (Complex.polarCoord.symm (ρ, t))

end Wigner.Strip.Interior
