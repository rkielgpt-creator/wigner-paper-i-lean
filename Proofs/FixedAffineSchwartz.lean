module
public import FixedSchwartzLift
public import FixedSchwartzTurn
@[expose] public section

/-! Pass a bound on the physical Schwartz form back through any
affine symplectic change of variables, preserving its norm constant. -/

noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Matrix
open scoped Matrix SchwartzMap ComplexInnerProductSpace
variable {d : ℕ}

theorem schwartz_affine_lift (b : PhaseX d) (S : Quad d)
    (h : S ∈ Matrix.symplecticGroup (Fin d) ℝ) :
    ∃ U : PhysicalH d ≃ₗᵢ[ℂ] PhysicalH d,
      (∀ {F}, IsSchwartzWave F → IsSchwartzWave (U F)) ∧
      ∀ F G x, wignerPhase (U F) (U G) x = wignerPhase F G (affSymp b S h x) := by
  obtain ⟨V,hV₀,hV⟩ := all_symplectic_hasLift (fun hf => hf.quarterTurn) S h
  let P := phaseShift (qCoord b) (pCoord b)
  refine ⟨P.trans V,?_,?_⟩
  · intro F hF
    exact hV₀ (((hF.position (qCoord b)).quarterTurn.position (-(pCoord b))).quarterTurn_symm)
  · intro F G x
    have hv := hV (P F) (P G) (splitP d x)
    change wignerPhase (V (P F)) (V (P G)) x = wignerPhase (P F) (P G) (sympP S h x) at hv
    rw [LinearIsometryEquiv.trans_apply,LinearIsometryEquiv.trans_apply,hv]
    exact wigner_phaseShift _ _ F G _ _

theorem cut_schwartz_transport (E : Set (PhaseX d)) (b : PhaseX d) (S : Quad d)
    (h : S ∈ Matrix.symplecticGroup (Fin d) ℝ) {C : ℝ}
    (hE : ∀ f g : 𝓢(Vec d,ℂ),
      ‖∫ x in (affSymp b S h) ⁻¹' E, wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x
        ∂phaseVolume d‖ ≤ C * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖)
    (f g : 𝓢(Vec d,ℂ)) :
    ‖∫ x in E, wignerPhase (f.toLp 2 volume) (g.toLp 2 volume) x ∂phaseVolume d‖ ≤
      C * ‖f.toLp 2 volume‖ * ‖g.toLp 2 volume‖ := by
  obtain ⟨U,hU,hW⟩ := schwartz_affine_lift b S h
  obtain ⟨f',hf⟩ := hU (F := f.toLp 2 volume) ⟨f,rfl⟩
  obtain ⟨g',hg⟩ := hU (F := g.toLp 2 volume) ⟨g,rfl⟩
  have hi := hE f' g'
  rw [hf,hg,U.norm_map,U.norm_map] at hi
  simp_rw [hW] at hi
  rw [(affSymp_preserving b S h).setIntegral_preimage_emb (affSymp_emb b S h)
    (wignerPhase (f.toLp 2 volume) (g.toLp 2 volume))] at hi
  exact hi

#print axioms schwartz_affine_lift
#print axioms cut_schwartz_transport
end Flandrin.FixedCount
