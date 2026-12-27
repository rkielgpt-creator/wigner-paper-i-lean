module
public import WalkMoyal

@[expose] public section

/-!
# Planar Weyl kernel, output variable first
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's setup.tex 13-18 at 51e85f4e, using Account 5's Wigner conventions.
-/
noncomputable section
namespace Wigner.Walk
open Wigner.Fock MeasureTheory Real
open scoped ComplexConjugate SchwartzMap ENNReal

def kernelSlice (h : ℝ) (a : ℂ → ℂ) (q t : ℝ) :=
  (2 * (π:ℂ) * h)⁻¹ * ∫ p : ℝ, a ⟨q,p⟩ * oscillation h p t

def weylKernel (h : ℝ) (a : ℂ → ℂ) (z : ℝ × ℝ) :=
  kernelSlice h a ((z.1+z.2)/2) (z.2-z.1)

def kernelEntry (K : ℝ × ℝ → ℂ) (f g : ℝ → ℂ) :=
  ∫ z : ℝ × ℝ, K z * (f z.2 * conj (g z.1))

def kernelCoords (u : ℝ × ℝ) : ℝ × ℝ :=
  (u.1-u.2/2,u.1+u.2/2)

@[simp] theorem weylKernel_coords (h : ℝ) (a : ℂ → ℂ) (u : ℝ × ℝ) :
    weylKernel h a (kernelCoords u) = kernelSlice h a u.1 u.2 := by
  unfold weylKernel kernelCoords
  dsimp
  ring_nf

end Wigner.Walk
