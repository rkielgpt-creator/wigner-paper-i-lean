module
public import WignerParity

@[expose] public section

/-!
# Reflection in momentum for the physical Wigner integral

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar team's
`setup.tex` 42 at 241ff29d, using Account 5's Wigner integrals.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory
open scoped ComplexConjugate

/-- Reversing momentum conjugates the oscillatory phase. -/
private theorem oscillation_reflected (h p y : ℝ) :
    Fock.oscillation h (-p) y = conj (Fock.oscillation h p y) := by
  simp [Fock.oscillation, ← Complex.exp_conj, neg_div]

/-- Complex conjugation of both waves reflects momentum in the Wigner integral. -/
theorem wignerLp_reflected (h : ℝ) (f g u v : WaveSpace)
    (hu : ⇑u =ᵐ[volume] fun x => conj (f x))
    (hv : ⇑v =ᵐ[volume] fun x => conj (g x)) (z : ℂ) :
    wignerLp h u v (conj z) = conj (wignerLp h f g z) := by
  rw [wignerLp, Complex.conj_re, Complex.conj_im, wigner_ae h _ _ hu hv, wignerLp,
    wigner, wigner, map_mul, map_inv₀, map_mul, map_mul, map_ofNat,
    Complex.conj_ofReal, Complex.conj_ofReal, ← integral_conj]
  simp only [oscillation_reflected, map_mul]

/-- Reflection in the real axis preserves planar Lebesgue measure. -/
theorem reflection_preserving : MeasurePreserving (conj : ℂ → ℂ) volume volume :=
  Complex.conjLIE.measurePreserving

#print axioms wignerLp_reflected
#print axioms reflection_preserving
end Wigner.Walk
