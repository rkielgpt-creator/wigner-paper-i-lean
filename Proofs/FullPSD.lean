module
public import FullEllipsoid
public import CompleteSquare
public import PhysicalCut

@[expose] public section
namespace Flandrin
open MeasureTheory Matrix Set Filter
open scoped Matrix ComplexInnerProductSpace
noncomputable section
theorem centered_contraction {d:ℕ} (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (h:Q.PosDef) (m:JIx (d+1)→ℝ) (R:ℝ) :
    ∃A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),‖A‖≤1 ∧ representsCut (centeredCut Q m R) A := by
  by_cases hR:0<R
  · obtain ⟨r,S,hs,L,g,hr,_,hL,hN,_⟩:=spd_physical_localization Q h m R hR
    exact ⟨L,hN.le.trans (vacuumMass_pos_lt_one r hr R hR).2.le,fun F G _=>hL F G⟩
  · refine ⟨0,by simp,?_⟩
    intro F G _; rw [setIntegral_measure_zero _ (radius_nonpos_null Q h m R (le_of_not_gt hR))]; simp
theorem affine_closed_contraction {d:ℕ} (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (h:Q.PosDef)
    (l:JIx (d+1)→ℝ) (k:ℝ) : ∃A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),‖A‖≤1 ∧ representsCut {x|affineEnergy Q l k x≤0} A := by
  let m:=shiftCenter Q l
  have he : {x|affineEnergy Q l k x≤0}=centeredCut Q m (qdot Q m m-k) := by
    ext x; change qdot Q (splitP _ x) (splitP _ x)+(splitP _ x ⬝ᵥ l)+k≤0 ↔ qdot Q (splitP _ x-m) (splitP _ x-m)≤qdot Q m m-k
    rw [centered_affine_quad Q h]; dsimp [m]; constructor <;> intro hh <;> linarith
  rw [he]; exact centered_contraction Q h m _
/-- Every affine quadratic sublevel with PSD Hessian, including unbounded,
degenerate, empty, and full cuts. The bounded operator is uniquely specified
by the actual Wigner integrals for all integrable pairs. -/
theorem psd_physical_localization {d:ℕ} (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (h:Q.PosSemidef)
    (l:JIx (d+1)→ℝ) (k:ℝ) :
    ∃!A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),‖A‖≤1 ∧ representsCut {x|affineEnergy Q l k x≤0} A := by
  apply actual_exhausted_cut (affineEnergy Q l k) euclidEnergy (affineEnergy_meas Q l k) euclidEnergy_meas
  · intro x; unfold euclidEnergy; rw [qdot_identity]; exact Finset.sum_nonneg fun i _=>sq_nonneg _
  · intro n
    let t:ℝ:=(n:ℝ)+1
    have ht : 0<t := by dsimp [t]; positivity
    let M:=Q+(t^2)⁻¹•1
    have hm : M.PosDef := regular_posDef Q h _ (inv_pos.mpr (sq_pos_of_pos ht))
    have he : regularCut (affineEnergy Q l k) euclidEnergy n={x|affineEnergy M l (k-1/t) x≤0} := by
      ext x
      change affineEnergy Q l k x+euclidEnergy x/t^2≤1/t ↔ affineEnergy M l (k-1/t) x≤0
      unfold affineEnergy M euclidEnergy; rw [qdot_small_diagonal]
      rw [div_eq_inv_mul]; constructor <;> intro h' <;> linarith
    rw [he]; exact affine_closed_contraction M hm l (k-1/t)
#print axioms psd_physical_localization
end
end Flandrin
