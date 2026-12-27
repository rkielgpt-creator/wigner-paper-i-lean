module
public import EntireCarrier

@[expose] public section

/-!
# The holomorphic polarization of the carrier kernel

OUR-ADAPTATION of Ryan Kielhorn's Wigner team proof in Paper I,
`unbounded.tex`, lines 278–287 and 324–338. The second variable here
is independent. Substitute the complex conjugate for the Hermitian kernel.
-/
noncomputable section
namespace Wigner.NegativeCorrection

def carrierPolar (F : ℂ → ℂ) (x : ℝ) (z w : ℂ) : ℂ :=
  Complex.exp ((z + w) * F (x + ((z - w) / 2) * Complex.I)) / (z + w)

theorem carrierPolar_real (F : ℂ → ℂ) (x m n : ℝ) :
    carrierPolar F x m n = carrierKernel F x m n := by
  unfold carrierPolar carrierKernel
  push_cast
  rfl

#print axioms carrierPolar_real

end Wigner.NegativeCorrection
