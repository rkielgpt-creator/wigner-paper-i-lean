module
public import FullPSD
public import FullWOT
public import Nonzero
public import ClassSharp

@[expose] public section
namespace Flandrin
open MeasureTheory Filter Set Matrix
open scoped Matrix ComplexInnerProductSpace Topology
noncomputable section
/-- Operational consequence on the entire natural domain of the literal
integral; no blanket L¹ assumption on Wigner of arbitrary L² is made. -/
theorem psd_wigner_bound {d:ℕ} (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (h:Q.PosSemidef)
    (l:JIx (d+1)→ℝ) (k:ℝ) (F G:PhysicalH (d+1)) (hI:Integrable (wignerPhase F G) (phaseVolume (d+1))) :
    ‖∫x in {x|affineEnergy Q l k x≤0},wignerPhase F G x ∂phaseVolume (d+1)‖≤‖G‖*‖F‖ := by
  obtain ⟨A,⟨hn,he⟩,_⟩:=psd_physical_localization Q h l k
  rw [he F G hI]; apply (norm_inner_le_norm G (A F)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg G)
  exact (A.le_opNorm F).trans ((mul_le_mul_of_nonneg_right hn (norm_nonneg F)).trans_eq (one_mul _))
#print axioms ellipsoid_class_sharp
#print axioms psd_wigner_bound
end
end Flandrin
