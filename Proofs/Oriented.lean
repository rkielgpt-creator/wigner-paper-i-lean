module
public import Transport
public import SympMeasure
public import SympCov
public import Translate
public import Mathlib.MeasureTheory.Group.MeasurableEquiv

@[expose] public section
namespace Flandrin
open MeasureTheory Matrix
open scoped ComplexInnerProductSpace Matrix
noncomputable section
def affSymp {d:ℕ} (b:PhaseX d) (S:Matrix (IndexP d) (IndexP d) ℝ) (h:S∈Matrix.symplecticGroup (Fin d) ℝ) (x:PhaseX d) := b+sympP S h x
theorem affSymp_preserving {d:ℕ} (b:PhaseX d) (S:Matrix (IndexP d) (IndexP d) ℝ) (h:S∈Matrix.symplecticGroup (Fin d) ℝ) :
    MeasurePreserving (affSymp b S h) (phaseVolume d) (phaseVolume d) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  exact (measurePreserving_add_left volume b).comp (sympP_preserving S h)
theorem affSymp_emb {d:ℕ} (b:PhaseX d) (S:Matrix (IndexP d) (IndexP d) ℝ) (h:S∈Matrix.symplecticGroup (Fin d) ℝ) :
    MeasurableEmbedding (affSymp b S h) :=
  (MeasurableEquiv.addLeft b).measurableEmbedding.comp (sympP S h).toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
theorem affSymp_wigner {d:ℕ} (b:PhaseX d) (S:Matrix (IndexP d) (IndexP d) ℝ) (h:S∈Matrix.symplecticGroup (Fin d) ℝ) :
    ∃U:PhysicalH d≃ₗᵢ[ℂ]PhysicalH d,∀F G x,wignerPhase (U F) (U G) x=wignerPhase F G (affSymp b S h x) := by
  obtain ⟨V,hV⟩:=all_symplectic_hasLift S h
  let P:=phaseShift (qCoord b) (pCoord b)
  use P.trans V; intro F G x
  have hv:=hV (P F) (P G) (splitP d x)
  change wignerPhase (V (P F)) (V (P G)) x=wignerPhase (P F) (P G) (sympP S h x) at hv
  rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,hv]
  exact wigner_phaseShift _ _ F G _ _
/-- Every affine symplectic image of every anisotropic Williamson ellipsoid:
literal L² Wigner integral, exact norm, and unique Gaussian norm-attainer. -/
theorem oriented_physical_localization {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R)
    (b:PhaseX (d+1)) (S:Matrix (IndexP (d+1)) (IndexP (d+1)) ℝ) (h:S∈Matrix.symplecticGroup (Fin (d+1)) ℝ) :
    ∃ (L:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)) (g:PhysicalH (d+1)),
    (∀F G,(∫ x in (affSymp b S h) ⁻¹' phaseCut (fun i=>(a i)⁻¹) R, wignerPhase F G x ∂phaseVolume (d+1))=⟪G,L F⟫) ∧
    ‖L‖=vacuumMass a R ∧ L g=(vacuumMass a R:ℂ)•g ∧ (∀x,wignerPhase g g x=gaussProf (affSymp b S h x)) ∧
    ∀f,‖L f‖=vacuumMass a R*‖f‖ → ∃c:ℂ,f=c•g := by
  obtain ⟨U,hU⟩:=affSymp_wigner b S h
  exact transport_localization a ha R hR _ (affSymp_preserving b S h) (affSymp_emb b S h) U hU
#print axioms oriented_physical_localization
end
end Flandrin
