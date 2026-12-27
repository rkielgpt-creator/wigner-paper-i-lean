module
public import HermitianCut
public import Forms
public import WeakCluster

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Filter Set
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
/-- Literal bounded operators for arbitrary finite-volume masks; all L² cross pairs. -/
theorem finite_physical_cut_operator {d:ℕ} (E:Set (PhaseX d)) [IsFiniteMeasure ((phaseVolume d).restrict E)] :
 ∃L:PhysicalH d→L[ℂ]PhysicalH d, IsSelfAdjoint L ∧
   ∀F G:PhysicalH d,(∫x in E,wignerPhase F G x ∂phaseVolume d)=⟪G,L F⟫ := by
  let μ:Measure (PhaseX d):=(phaseVolume d).restrict E
  let B:PhysicalH d→ₗ⋆[ℂ] PhysicalH d→ₗ[ℂ]ℂ :=
    LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (fun f g=>physicalForm μ g f)
     (fun f j g=>form_addR μ g f j)
     (fun c f g=>form_smulR μ c g f)
     (fun f g j=>form_addL μ g j f)
     (fun c f g=>form_smulL μ c g f)
  let D:=μ.real univ*Real.pi⁻¹^d
  have hb (f g:PhysicalH d) : ‖B f g‖≤D*‖f‖*‖g‖ := physicalForm_bound μ g f
  let C:=B.mkContinuous₂ D hb
  let L:=InnerProductSpace.continuousLinearMapOfBilin C
  have hc (f g:PhysicalH d) : ⟪L f,g⟫=physicalForm μ g f :=
    InnerProductSpace.continuousLinearMapOfBilin_apply C f g
  have h (f g:PhysicalH d) : (∫x in E,wignerPhase f g x ∂phaseVolume d)=⟪g,L f⟫ := by
    rw [←inner_conj_symm,hc];unfold physicalForm;rw [←integral_conj]
    apply integral_congr_ae;apply ae_of_all;intro x
    exact (wigner_conj_swap g f x).symm
  exact ⟨L,representsCut_selfadjoint (fun f g _=>h f g),h⟩
#print axioms finite_physical_cut_operator
end
end Flandrin