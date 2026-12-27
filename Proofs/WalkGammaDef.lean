module
public import WalkScale

@[expose] public section

/-!
# Absolute majorant for the physical planar walk series
OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 123-132 at bbef314e.
-/
noncomputable section
namespace Wigner.Walk

def gammaBound (n k : ℕ) : ℝ :=
  (n : ℝ)^k * Real.Gamma (1 + (k : ℝ)/2) /
    ((2 : ℝ)^((k : ℝ)/2) * (k.factorial : ℝ))

end Wigner.Walk
