module
public import Williamson
public import CutCoords
public import Mass

@[expose] public section
namespace Flandrin
open MeasureTheory Matrix Set
open scoped ComplexInnerProductSpace Matrix
noncomputable section
/-- Full sharp ellipsoid localization, starting from an arbitrary input SPD
matrix, not from assumed symplectic diagonalization data. -/
theorem spd_physical_localization {d:ℕ} (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ)
    (h:Q.PosDef) (m:JIx (d+1)→ℝ) (R:ℝ) (hR:0<R) :
    ∃ (r:Fin (d+1)→ℝ) (S:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hs:S∈symplecticGroup (Fin (d+1)) ℝ)
      (L:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1)) (g:PhysicalH (d+1)),
    (∀i,0<r i) ∧ Q=Sᵀ*frameDiag r*S ∧
    (∀F G,(∫x in centeredCut Q m R,wignerPhase F G x ∂phaseVolume (d+1))=⟪G,L F⟫) ∧
    ‖L‖=vacuumMass r R ∧ L g=(vacuumMass r R:ℂ)•g ∧
    (∀x,wignerPhase g g x=gaussProf (affSymp ((splitP (d+1)).symm (-(S *ᵥ m))) S hs x)) ∧
    ∀f,‖L f‖=vacuumMass r R*‖f‖ → ∃c:ℂ,f=c•g := by
  obtain ⟨r,S,hr,hs,he⟩:=matrix_williamson Q h
  obtain ⟨L,g,hm,hN,hg,hG,hu⟩:=oriented_physical_localization r hr R hR ((splitP _).symm (-(S *ᵥ m))) S hs
  exact ⟨r,S,hs,L,g,hr,he,by rw [centeredCut_eq Q m r S hs he R]; exact hm,hN,hg,hG,hu⟩
#print axioms spd_physical_localization
end
end Flandrin
