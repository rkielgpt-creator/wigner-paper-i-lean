module
public import PositiveTwoShears
public import FiniteWeyl
public import ShearGeometry

@[expose] public section
namespace Flandrin
open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace
noncomputable section
theorem opposing_symplectic_ellipsoids_unbounded (d:ℕ) (hd:5≤d) {e:ℝ} (he:0<e) (M:ℝ) :
 ∃ R:ℝ,0<R ∧ ∃L:PhysicalH d→L[ℂ]PhysicalH d, IsSelfAdjoint L ∧ M<‖L‖ ∧
 (∀F G:PhysicalH d,(∫x in ((tiltPhase (e/2)) ⁻¹' phaseCut (fun _=>1) R) ∩
                         ((tiltPhase (-(e/2))) ⁻¹' phaseCut (fun _=>1) R),
    wignerPhase F G x ∂phaseVolume d)=⟪G,L F⟫) ∧ ∃G:PhysicalH d,‖G‖=1 ∧ M<(⟪G,L G⟫:ℂ).re := by
  obtain ⟨R,hR,G,hG,hpos⟩:=fixed_two_shear_unbounded d hd he M
  let E:Set (PhaseX d):=shearCut (1+e^2/4) e R
  letI : IsFiniteMeasure ((phaseVolume d).restrict E):=common_shear_finite e R hR.le
  obtain ⟨L,hL,h⟩:=finite_physical_cut_operator E
  change M<(∫x in E,wignerPhase G G x ∂phaseVolume d).re at hpos
  rw [h] at hpos
  have hb: (⟪G,L G⟫:ℂ).re ≤ ‖L‖ := by
    apply (Complex.re_le_norm _).trans
    apply (norm_inner_le_norm G (L G)).trans
    rw [hG,one_mul]
    simpa [hG] using L.le_opNorm G
  refine ⟨R,hR,L,hL,hpos.trans_le hb,?_,G,hG,hpos⟩
  rw [←common_shear_balls]
  exact h
#print axioms opposing_symplectic_ellipsoids_unbounded
end
end Flandrin