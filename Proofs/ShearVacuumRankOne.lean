module
public import ShearVacuumSchur
public import CompareSign
public import SupplementGraphStreetArray

@[expose] public section
noncomputable section
namespace Flandrin.Graph
open InverseCutoff Wigner.SupplementPV
variable {d : ℕ} {ε : ℝ}

/-- Uniformity in the two character frequencies is needed for multiplication
by a smooth local amplitude. The mask may include any finite set of pairs. -/
def ProfileNorm (P Q : Mat d) : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ M : ℝ, 0 ≤ M ∧
    ∀ R : ℝ, 1 ≤ R → ∀ (n : ℕ) (a b : ℝ) (s : Finset MaskIndex)
      (F : PhysicalH d →L[ℂ] PhysicalH d),
      (∀ v, F v = profileVector P Q s R r n a b v) → ‖F‖ ≤ M

theorem mask_from_one_mode (hd : 0 < d) (h : modeScalarInput ε)
    (hs : SeparatedEstimate (shearAxis d ε) (shearAxis d (-ε))) :
    ProfileNorm (shearAxis d ε) (shearAxis d (-ε)) :=
  mask_norm hd (shearAxis_positive d ε) (shearAxis_positive d (-ε))
    (h.both d).1 (h.both d).2 hs

theorem mask_from_street (hd : 0 < d) (h : StreetArrayBound ε)
    (hs : SeparatedEstimate (shearAxis d ε) (shearAxis d (-ε))) :
    ProfileNorm (shearAxis d ε) (shearAxis d (-ε)) :=
  mask_from_one_mode hd h.scalar hs

#print axioms mask_from_one_mode
#print axioms mask_from_street
end Flandrin.Graph
