module
public import WignerSupplementLiteralStreetOddSquareDot

@[expose] public section

/-! The central odd-square lemma requires only the author's
specialized scalar estimate for one opposing-shear mode. The
verified sign transport supplies the reverse order. No general
analytic Radon hypothesis, and no scalar proof, is asserted. -/

noncomputable section
namespace Flandrin.InverseCutoff
open Wigner.SupplementPV Flandrin.Graph FixedCount
open scoped Real

/-- The exact specialized scalar input is enough. Both radius-dependent
physical ProfileNorm hypotheses are actual consequences of the
author's one-mode sign transport and verified separated-band theorem. -/
theorem actualOddSquare_from_modeScalarInput_dot (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (h : modeScalarInput ε) :
    ∀ W : ℝ, 0 < W → ∃ w : ℝ, 0 < w ∧ w ≤ W ∧
      finiteControl d ε (oddLeg w) (oddLeg w) := by
  obtain ⟨hp,hq⟩ := h.both d
  have hplus : ProfileNorm (shearAxis d ε) (shearAxis d (-ε)) :=
    physical_profile_norm hd (shearAxis_positive d ε) (shearAxis_positive d (-ε)) hp hq
  have hminus : ProfileNorm (shearAxis d (-ε)) (shearAxis d (-(-ε))) := by
    simpa only [neg_neg] using
      (physical_profile_norm hd (shearAxis_positive d (-ε)) (shearAxis_positive d ε) hq hp)
  exact actualOddSquare_from_literalProfileNorm_dot d hd ε hplus hminus

/-- The literal unmodulated cancelling-array estimate for just this
single shear pair supplies the specialized modulated scalar input.
No global LocalStreetRadon assertion is required. -/
theorem actualOddSquare_from_streetArrayBound_dot (d : ℕ) (hd : 0 < d)
    (ε : ℝ) (h : StreetArrayBound ε) :
    ∀ W : ℝ, 0 < W → ∃ w : ℝ, 0 < w ∧ w ≤ W ∧
      finiteControl d ε (oddLeg w) (oddLeg w) :=
  actualOddSquare_from_modeScalarInput_dot d hd ε h.scalar

#print axioms actualOddSquare_from_modeScalarInput_dot
#print axioms actualOddSquare_from_streetArrayBound_dot
end Flandrin.InverseCutoff
