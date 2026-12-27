module
public import CovGroup
public import PivotFactors

@[expose] public section
namespace Flandrin
open Matrix
open scoped Matrix
noncomputable section
/-- Physical metaplectic covariance (no choice of the phase of the unitary is needed). -/
theorem all_symplectic_hasLift {d:ℕ} (S:Matrix (IndexP d) (IndexP d) ℝ) (h:S∈Matrix.symplecticGroup (Fin d) ℝ) :
    hasPhysicalLift S := by
  obtain ⟨A,B,C,D,t,hA,h0,he⟩:=symp_pivot_factors S h
  rw [he]
  exact lift_mul (block_hasLift A B C D h0 hA) (lift_lower _ (scalar_lower_symm t))
#print axioms all_symplectic_hasLift
end
end Flandrin
