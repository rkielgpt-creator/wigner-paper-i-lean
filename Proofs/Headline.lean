module
public import SharpQuadratic

@[expose] public section
namespace Flandrin
open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Matrix ComplexInnerProductSpace Topology
noncomputable section
/-- A single physical headline, explicitly asserting that the attainer is
nonzero, the probability is for the independent exponential product law,
and the entire set of norm-attainers is precisely the Gaussian line. -/
theorem ellipsoid_probability_and_attainers {d:ℕ}
    (Q:Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ:Q.PosDef)
    (m:JIx (d+1)→ℝ) (R:ℝ) (hR:0<R) :
    ∃ (r:Fin (d+1)→ℝ) (S:Matrix (JIx (d+1)) (JIx (d+1)) ℝ)
      (hS:S∈symplecticGroup (Fin (d+1)) ℝ) (A:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1))
      (g:PhysicalH (d+1)),
    (∀i,0<r i) ∧ Q=Sᵀ*frameDiag r*S ∧
    (∀F G,(∫x in centeredCut Q m R,wignerPhase F G x ∂phaseVolume (d+1))=⟪G,A F⟫) ∧
    (∀B:PhysicalH (d+1)→L[ℂ]PhysicalH (d+1),representsCut (centeredCut Q m R) B→B=A) ∧
    ‖A‖=(expVector r).real {y|sumLaw y<R} ∧ 0<‖A‖ ∧ ‖A‖<1 ∧ g≠0 ∧
    A g=(‖A‖:ℂ)•g ∧
    (∀x,wignerPhase g g x=gaussProf (affSymp ((splitP (d+1)).symm (-(S *ᵥ m))) S hS x)) ∧
    ∀f,‖A f‖=‖A‖*‖f‖ ↔ ∃c:ℂ,f=c•g := by
  obtain ⟨r,S,hS,A,g,hr,hQ',hint,hN,hg,hW,huniq⟩:=spd_physical_localization Q hQ m R hR
  obtain ⟨hp,hl⟩:=vacuumMass_pos_lt_one r hr R hR
  have he : A g=(‖A‖:ℂ)•g := by rwa [hN]
  refine ⟨r,S,hS,A,g,hr,hQ',hint,?_,hN.trans (vacuumMass_prob r hr R hR),by rwa [hN],
    by rwa [hN],squeezed_extremizer_nonzero g _ hW,he,hW,?_⟩
  · exact fun B hb=>representsCut_unique hb (fun F G _=>hint F G)
  · intro f; constructor
    · rw [hN]; exact huniq f
    · rintro ⟨c,rfl⟩
      rw [A.map_smul,he,norm_smul,norm_smul,norm_smul]
      simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg A)]
      ring
#print axioms ellipsoid_probability_and_attainers
#print axioms psd_physical_localization
#print axioms ellipsoid_class_sharp
end
end Flandrin
