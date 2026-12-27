module
public import OpposingEllipsoids
public import SchwartzRayleigh

@[expose] public section

/-!
# Proposition 6.2 with a normalized Schwartz witness

OUR-ADAPTATION of the opposing shear argument in
`expanded/integrated-draft/opposing-shears.tex` at
37937ab3fd8f2eaefcfdee99b09dd80ef641270f. The fixed pair and positive
threshold argument are the existing PNP-seat construction, formalized in
`OpposingEllipsoids`. Density transfers its strict inequality to an actual
Schwartz test at the same threshold. The test need not retain the original
squeezed-Gaussian formula.
-/

namespace Flandrin

open MeasureTheory Complex Set
open scoped ComplexInnerProductSpace
noncomputable section

/-- Fix the dimension and the positive shear before choosing the target.
The operator represents all L² pairs, and the displayed integral uses the
Schwartz function itself in the literal lag formula. -/
theorem opposing_symplectic_ellipsoids_schwartz (d : ℕ) (hd : 5 ≤ d) {e : ℝ}
    (he : 0 < e) (M : ℝ) :
    ∃ R : ℝ, 0 < R ∧
      let E : Set (PhaseX d) := {x | shearS (1 + e ^ 2 / 4) x + e * |shearT x| ≤ R}
      ∃ L : PhysicalH d →L[ℂ] PhysicalH d, IsSelfAdjoint L ∧ M < ‖L‖ ∧
        (∀ F G : PhysicalH d, (∫ x in E, wignerPhase F G x ∂phaseVolume d) = ⟪G, L F⟫) ∧
        ∃ f : SchwartzMap (Fin d → ℝ) ℂ, ‖f.toLp 2 volume‖ = 1 ∧
          (∫ y, ‖f y‖ ^ 2) = 1 ∧
          IntegrableOn (fun x => wignerN f f (qCoord x) (pCoord x)) E (phaseVolume d) ∧
          (∫ x in E, wignerN f f (qCoord x) (pCoord x) ∂phaseVolume d) =
            ⟪f.toLp 2 volume, L (f.toLp 2 volume)⟫ ∧
          M < (⟪f.toLp 2 volume, L (f.toLp 2 volume)⟫ : ℂ).re ∧
          M < (∫ x in E, wignerN f f (qCoord x) (pCoord x) ∂phaseVolume d).re := by
  obtain ⟨R, hR, L, hL, hnorm, hpair, G, hG, hpos⟩ :=
    opposing_symplectic_ellipsoids_unbounded d hd he M
  obtain ⟨f, hf, hgain⟩ := schwartz_rayleigh_gt L M hG hpos
  let E : Set (PhaseX d) := {x | shearS (1 + e ^ 2 / 4) x + e * |shearT x| ≤ R}
  have hE : shearCut (d := d) (1 + e ^ 2 / 4) e R = E := shearCut_eq _ _ _ he.le
  rw [← common_shear_balls, hE] at hpair
  let _ : IsFiniteMeasure ((phaseVolume d).restrict E) := by
    rw [← hE]
    exact common_shear_finite e R hR.le
  have hw : (fun x : PhaseX d => wignerN f f (qCoord x) (pCoord x)) =
      wignerPhase (f.toLp 2 volume) (f.toLp 2 volume) := funext (schwartz_wigner_eq f f)
  have hi : IntegrableOn (fun x => wignerN f f (qCoord x) (pCoord x)) E (phaseVolume d) := by
    rw [hw]
    exact phase_L1 _ _ _
  have heq : (∫ x in E, wignerN f f (qCoord x) (pCoord x) ∂phaseVolume d) =
      ⟪f.toLp 2 volume, L (f.toLp 2 volume)⟫ := by
    rw [hw]
    exact hpair _ _
  exact ⟨R, hR, L, hL, hnorm, hpair, f, hf, schwartz_integral_norm_sq f hf,
    hi, heq, hgain, by rw [heq]; exact hgain⟩

#print axioms opposing_symplectic_ellipsoids_schwartz

end
end Flandrin
