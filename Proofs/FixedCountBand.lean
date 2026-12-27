module
public import FixedCountSigned

@[expose] public section
/-! # Coordinate bands for the cancellation decomposition -/

noncomputable section
namespace Flandrin.FixedCount.Difference
open Set
variable {ι : Type*} [DecidableEq ι]

def symCut (lo hi : ℝ) : Set ℝ := {x | lo ≤ |x| ∧ |x| ≤ hi}

def bandAxis (ε U : ι → ℝ) (A Z : Finset ι) (i : ι) : Set ℝ :=
  if i ∈ Z then Icc 1 2 else if i ∈ A then symCut (ε i) (min 1 (U i))
  else symCut (max (ε i) 1) (U i)

def band (ε U : ι → ℝ) (A Z : Finset ι) : Set (ι → ℝ) :=
  Set.univ.pi (bandAxis ε U A Z)

end Flandrin.FixedCount.Difference
