module
public import WignerParity

@[expose] public section

/-!
# Displacements for the planar walk
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 21-31 and walk.tex 18-25 at cb87dfbe. We use Account 5's
actual reflection isometry on complex L² and identify the plane with ℂ.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock

def wedge (a b : ℂ) : ℝ := a.re*b.im - a.im*b.re
def parity (h : ℝ) (a : ℂ) := parityIsometry h a.re a.im
def disp (h : ℝ) (a : ℂ) : WaveSpace →ₗᵢ[ℂ] WaveSpace :=
  (parity h (a/2)).comp (parity h 0)
def weylPhase (h s : ℝ) : ℂ := Complex.exp (-(s : ℂ) * Complex.I / h)
end Wigner.Walk
