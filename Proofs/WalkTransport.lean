module
public import WignerParity

@[expose] public section

/-!
# Physical implementation of a change in phase coordinates
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 30-42 at 32b38a93. The walk uses unit Planck scale.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock

def Implements (T : ℂ → ℂ) : Prop :=
  ∃ U : WaveSpace ≃ₗᵢ[ℂ] WaveSpace, ∀ (f g : WaveSpace) (z : ℂ),
    wignerLp 1 (U f) (U g) (T z) = wignerLp 1 f g z

theorem Implements.comp {S T : ℂ → ℂ} (hs : Implements S) (ht : Implements T) :
    Implements (S ∘ T) := by
  obtain ⟨U,hU⟩ := hs
  obtain ⟨V,hV⟩ := ht
  exact ⟨V.trans U, fun f g z => (hU (V f) (V g) (T z)).trans (hV f g z)⟩

theorem Implements.identity : Implements id :=
  ⟨LinearIsometryEquiv.refl ℂ _, fun _ _ _ => rfl⟩

def phaseChirp (c : ℝ) (z : ℂ) : ℂ := ⟨z.re, z.im + c*z.re⟩
def phaseQuarter (z : ℂ) : ℂ := ⟨z.im, -z.re⟩

#print axioms Implements.comp
end Wigner.Walk
