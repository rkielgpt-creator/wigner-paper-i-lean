module
public import WignerParity

@[expose] public section

/-!
# Complex conjugation on wave functions
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 42 at 241ff29d, using Account 5's WaveSpace.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory
open scoped ComplexConjugate

/-- Pointwise complex conjugation on L² equivalence classes. -/
def waveConj : WaveSpace → WaveSpace := star

theorem waveConj_ae (f : WaveSpace) :
    ⇑(waveConj f) =ᵐ[volume] fun x => conj (f x) :=
  Lp.coeFn_star f

theorem waveConj_involutive : Function.Involutive waveConj :=
  star_involutive

theorem waveConj_add (f g : WaveSpace) :
    waveConj (f + g) = waveConj f + waveConj g := by
  apply Lp.ext
  filter_upwards [waveConj_ae (f + g), Lp.coeFn_add f g,
    Lp.coeFn_add (waveConj f) (waveConj g), waveConj_ae f, waveConj_ae g]
    with x h₁ h₂ h₃ hf hg
  rw [h₁, h₂, Pi.add_apply, map_add, h₃, Pi.add_apply, hf, hg]

theorem waveConj_smul (a : ℂ) (f : WaveSpace) :
    waveConj (a • f) = conj a • waveConj f := by
  apply Lp.ext
  filter_upwards [waveConj_ae (a • f), Lp.coeFn_smul a f,
    Lp.coeFn_smul (conj a) (waveConj f), waveConj_ae f] with x h₁ h₂ h₃ hf
  rw [h₁, h₂, Pi.smul_apply, smul_eq_mul, map_mul, h₃, Pi.smul_apply, smul_eq_mul, hf]

theorem waveConj_norm (f : WaveSpace) : ‖waveConj f‖ = ‖f‖ := by
  apply Lp.norm_eq_norm_of_ae_eq
  filter_upwards [waveConj_ae f] with x hx
  rw [hx, RCLike.norm_conj]

theorem waveConj_inner (f g : WaveSpace) :
    inner ℂ (waveConj f) (waveConj g) = conj (inner ℂ f g) := by
  rw [L2.inner_def, L2.inner_def, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [waveConj_ae f, waveConj_ae g] with x hf hg
  rw [RCLike.inner_apply, RCLike.inner_apply, hf, hg, map_mul]

#print axioms waveConj_ae
#print axioms waveConj_involutive
#print axioms waveConj_add
#print axioms waveConj_smul
#print axioms waveConj_norm
#print axioms waveConj_inner
end Wigner.Walk
