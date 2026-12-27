module
public import FullPSD
public import FullWOT

@[expose] public section
namespace Flandrin
open MeasureTheory Filter Set Matrix
open scoped Matrix ComplexInnerProductSpace Topology
noncomputable section
theorem regular_affine_cut_contraction {d:ℕ} (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (h:Q.PosSemidef)
    (l:JIx (d+1)→ℝ) (k:ℝ) (n:ℕ) :
    ∃A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),‖A‖≤1 ∧ representsCut (regularCut (affineEnergy Q l k) euclidEnergy n) A := by
  let t:ℝ:=(n:ℝ)+1
  have ht : 0<t := by dsimp [t]; positivity
  let M:=Q+(t^2)⁻¹•1
  have hm : M.PosDef := regular_posDef Q h _ (inv_pos.mpr (sq_pos_of_pos ht))
  have he : regularCut (affineEnergy Q l k) euclidEnergy n={x|affineEnergy M l (k-1/t) x≤0} := by
    ext x
    change affineEnergy Q l k x+euclidEnergy x/t^2≤1/t ↔ affineEnergy M l (k-1/t) x≤0
    unfold affineEnergy M euclidEnergy; rw [qdot_small_diagonal]
    rw [div_eq_inv_mul]; constructor <;> intro h' <;> linarith
  rw [he]; exact (psd_physical_localization M hm.posSemidef l (k-1/t)).exists

/-- The regularized operators actually converge along the ordinary sequence
in the weak operator topology, not only along a selected ultrafilter. -/
theorem psd_regularizations_weak_limit {d:ℕ}
    (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (h:Q.PosSemidef) (l:JIx (d+1)→ℝ) (k:ℝ) :
    ∃ (L:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1))
      (A:ℕ→PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)),
    ‖L‖≤1 ∧ representsCut {x|affineEnergy Q l k x≤0} L ∧
    (∀n,‖A n‖≤1 ∧ representsCut (regularCut (affineEnergy Q l k) euclidEnergy n) (A n)) ∧
    ∀F G,Tendsto (fun n=>⟪G,A n F⟫) atTop (𝓝 ⟪G,L F⟫) := by
  choose A hN hA using regular_affine_cut_contraction Q h l k
  obtain ⟨L,⟨hL,hW⟩,_⟩:=psd_physical_localization Q h l k
  refine ⟨L,A,hL,hW,fun n=>⟨hN n,hA n⟩,?_⟩
  apply exhaustion_weak_tendsto _ _ (affineEnergy_meas Q l k) euclidEnergy_meas _ A hN hA L hW
  intro x; unfold euclidEnergy; rw [qdot_identity]; exact Finset.sum_nonneg fun i _=>sq_nonneg _
#print axioms psd_regularizations_weak_limit
end
end Flandrin
