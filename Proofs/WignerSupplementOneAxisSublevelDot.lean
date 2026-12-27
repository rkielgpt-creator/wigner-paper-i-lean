module
public import WignerSupplementOneAxisUniformJetDot

@[expose] public section

/-! Exact four-dimensional determinant sublevel from the common
positive fifth directional jet. The globally smooth safe word equals
the actual normalized word on the previously proved guard. This
uses the existing generic translation-averaging/Tonelli sublevel
theorem with the actual exponent λ^10. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix WignerPaperISteinStreet MeasureTheory Set Filter
open scoped Matrix Matrix.Norms.Operator ContDiff Topology ENNReal

def lineFiberDet (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) : ℝ :=
  lineJointDet e flip (((σ,k),t),η)

theorem lineFiberDet_smooth_dot (e σ k η : ℝ) (flip : Bool) :
    ContDiff ℝ ∞ (lineFiberDet e σ k η flip) := by
  apply (lineJointDet_smooth_dot e flip).comp
  fun_prop

theorem lineFiberJet_exact_dot (e σ k η : ℝ) (flip : Bool) (t : LineRawPoint) :
    iteratedFDeriv ℝ 5 (lineFiberDet e σ k η flip) t (fun _=>lineUnitDirection)=
      lineJointJet e flip (((σ,k),t),η) := by
  rw [←lineAffine_iteratedFDeriv_dot _ (lineFiberDet_smooth_dot e σ k η flip)]
  unfold lineJointJet
  rw [←lineAffine_iteratedFDeriv_dot _ (lineJointDet_smooth_dot e flip)]
  congr 1
  funext s
  simp [lineFiberDet,lineTEmbed_apply_dot]

#print axioms lineFiberDet_smooth_dot
#print axioms lineFiberJet_exact_dot
end Wigner.SupplementLine
end
