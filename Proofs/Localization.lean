module
public import Forms
public import DiagPair
public import Window

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace ComplexConjugate
noncomputable section
/-- No surrogate assumption: this equality computes the literal Wigner
integral over the bounded Williamson-diagonal ellipsoid for arbitrary physical
L² wavefunctions in any positive dimension. -/
theorem diagonal_physical_localization {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R)
    (F G:PhysicalH (d+1)) :
    (∫ x in phaseCut (fun i=>(a i)⁻¹) R, wignerPhase F G x ∂phaseVolume (d+1))=
      ⟪G,ellipsoidDiag a ha R hR F⟫ := by
  let rates (i:Fin (d+1)):=(a i)⁻¹
  let μ:Measure (PhaseX (d+1)):=(phaseVolume (d+1)).restrict (phaseCut rates R)
  letI : IsFiniteMeasure μ := phaseCut_finite rates (fun i=>inv_pos.mpr (ha i)) R hR.le
  apply actualForm_extension μ _ _ F G
  intro z w
  rw [operator_packet_cut]
  unfold physicalForm packetCut
  apply integral_congr_ae; apply Filter.Eventually.of_forall; intro x
  unfold wignerPhase
  exact (wigner_hilbert _ _ _ _ Filter.EventuallyEq.rfl Filter.EventuallyEq.rfl _ _).trans
   (wigner_hilbert (packetVec z) (packetVec w) _ _ (packetLp_ae z) (packetLp_ae w) _ _).symm
/-- Unique true bounded physical operator determined by the observable
matrix elements; its exact norm and all extremizers were proved in Ellipsoid. -/
theorem diagonal_physical_norm_unique {d:ℕ} (a:Fin (d+1)→ℝ) (ha:∀i,0<a i) (R:ℝ) (hR:0<R) :
    ∃A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),
    (∀F G,(∫ x in phaseCut (fun i=>(a i)⁻¹) R, wignerPhase F G x ∂phaseVolume (d+1))=⟪G,A F⟫) ∧
    ‖A‖=vacuumMass a R ∧ A (packetLp 0)=(vacuumMass a R:ℂ)•packetLp 0 ∧
    ∀f,‖A f‖=vacuumMass a R*‖f‖ → ∃c:ℂ,f=c•packetLp 0 :=
    ⟨ellipsoidDiag a ha R hR,diagonal_physical_localization a ha R hR,ellipseDiag_norm a ha R hR,
     ellipseDiag_vacuum a ha R hR,ellipseDiag_unique a ha R hR⟩
#print axioms diagonal_physical_localization
#print axioms diagonal_physical_norm_unique
end
end Flandrin
