module
public import ShearVacuumFrequencyMask
@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal.Swap
open Complex MeasureTheory InverseCutoff Graph Filter
open scoped ComplexInnerProductSpace ComplexConjugate Real
variable {d : ℕ}

open ContinuousLinearMap
variable {ι : Type*}
def smallOutput (X : PhysOp d) (H P : ι → PhysOp d) (q : ι) : PhysOp d :=
  (X.comp (H q)).comp (P q)

def remainder (X : PhysOp d) (H P : ι → PhysOp d) (q : ι) : PhysOp d :=
  H q - smallOutput X H P q

theorem remainder_split (X : PhysOp d) (H P : ι → PhysOp d) (q : ι) :
    remainder X H P q =
      (ContinuousLinearMap.id ℂ (PhysicalH d)-X).comp (H q) +
      (X.comp (H q)).comp (ContinuousLinearMap.id ℂ (PhysicalH d)-P q) := by
  apply ContinuousLinearMap.ext
  intro f
  simp only [remainder,smallOutput,sub_apply,comp_apply,id_apply,add_apply,map_sub]
  abel

/-- Exact order of the two position cutoffs after rotation and
transposition. The input annulus becomes a multiplier on the left.
The output cutoff does not depend on the shell. -/
theorem small_sum_identity (ε : ℝ) (s : Finset ι) (X : PhysOp d) (H P : ι → PhysOp d)
    (hh : ∀ q ∈ s, transform d ε (H q) = H q) :
    transform d ε (∑ q ∈ s, smallOutput X H P q) =
      ((∑ q ∈ s, (transform d ε (P q)).comp (remainder X H P q)) +
        ∑ q ∈ s, (transform d ε (P q)).comp (smallOutput X H P q)).comp
        (transform d ε X) := by
  rw [map_sum,← Finset.sum_add_distrib,ContinuousLinearMap.finsetSum_comp]
  apply Finset.sum_congr rfl
  intro q hq
  rw [← ContinuousLinearMap.comp_add,remainder,sub_add_cancel]
  unfold smallOutput
  rw [transform_comp,transform_comp,hh q hq,ContinuousLinearMap.comp_assoc]

/-- Reduction of the small-output sum to the two large-output bounds
and an absolutely summable Fourier localization error. -/
theorem ordered_bound (ε : ℝ) (s : Finset ι) (X : PhysOp d) (H P : ι → PhysOp d)
    (hh : ∀ q ∈ s, transform d ε (H q) = H q) (hx : ‖X‖ ≤ 1)
    {C D E : ℝ}
    (hg : ‖∑ q ∈ s, remainder X H P q‖ ≤ C)
    (hL : ‖∑ q ∈ s, (transform d ε (P q)).comp (remainder X H P q)‖ ≤ D)
    (he : (∑ q ∈ s, ‖(transform d ε (P q)).comp (smallOutput X H P q)‖) ≤ E) :
    ‖∑ q ∈ s, H q‖ ≤ C + (D+E) := by
  have hb : ‖∑ q ∈ s, smallOutput X H P q‖ ≤ D+E := by
    rw [← (transform d ε).norm_map (∑ q ∈ s, smallOutput X H P q),
      small_sum_identity ε s X H P hh]
    refine (opNorm_comp_le _ _).trans ?_
    rw [LinearIsometry.norm_map]
    exact (mul_le_of_le_one_right (norm_nonneg _) hx).trans
      ((norm_add_le _ _).trans (add_le_add hL ((norm_sum_le _ _).trans he)))
  have hsum : (∑ q ∈ s, H q) =
      (∑ q ∈ s, remainder X H P q) + ∑ q ∈ s, smallOutput X H P q := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => (sub_add_cancel (H q) (smallOutput X H P q)).symm
  rw [hsum]
  exact (norm_add_le _ _).trans (add_le_add hg hb)

#print axioms remainder_split
#print axioms small_sum_identity
#print axioms ordered_bound
end Flandrin.OpposingGlobal.Swap
