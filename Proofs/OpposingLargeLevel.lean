module
public import OpposingSchwartz

@[expose] public section

/-!
# Opposing shears at arbitrarily large levels

OUR-ADAPTATION of Ryan Kielhorn's Wigner project, Paper I intersection
supplement, `diverge.tex` 315–318. We use the finite volume of a fixed
larger shear cut, which suffices without computing the ball volume.
The normalized Schwartz witness comes from `OpposingSchwartz`.
-/

namespace Flandrin
open MeasureTheory
open scoped ComplexInnerProductSpace

/-- All positive levels up to `S` have a common upper bound for unit tests. -/
private theorem opposing_level_bound {d : ℕ} {e R S : ℝ} (he : 0 < e)
    (hR : 0 < R) (hRS : R ≤ S) (F : PhysicalH d) (hF : ‖F‖ = 1) :
    (∫ x in {x | shearS (1 + e ^ 2 / 4) x + e * |shearT x| ≤ R},
      wignerPhase F F x ∂phaseVolume d).re ≤
    (phaseVolume d).real (shearCut (1 + e ^ 2 / 4) e S) * Real.pi⁻¹ ^ d := by
  rw [← shearCut_eq _ _ _ he.le]
  let E := fun t => shearCut (d := d) (1 + e ^ 2 / 4) e t
  have hsub : E R ⊆ E S := fun _ hx => ⟨hx.1.trans hRS, hx.2.trans hRS⟩
  have hvol := (common_shear_finite (d := d) e S (hR.le.trans hRS)).measure_univ_lt_top
  rw [Measure.restrict_apply_univ] at hvol
  have : IsFiniteMeasure ((phaseVolume d).restrict (E R)) := common_shear_finite e R hR.le
  have hb := physicalForm_bound ((phaseVolume d).restrict (E R)) F F
  rw [hF, mul_one, mul_one, measureReal_restrict_apply_univ] at hb
  exact (Complex.re_le_norm _).trans (hb.trans (mul_le_mul_of_nonneg_right
    (measureReal_mono hsub hvol.ne) (by positivity)))

/-- Fix the dimension and positive shear. For any prescribed gain and
lower cutoff on the common quadratic level there is a positive level above
the cutoff with a unit Schwartz witness and its physical operator. -/
theorem opposing_schwartz_large_level (d : ℕ) (hd : 5 ≤ d) {e : ℝ}
    (he : 0 < e) (M R₀ : ℝ) :
    ∃ R : ℝ, 0 < R ∧ R₀ < R ∧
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
  let C := (phaseVolume d).real (shearCut (1 + e ^ 2 / 4) e R₀) * Real.pi⁻¹ ^ d
  obtain ⟨R, hR, L, hL, hn, hpair, f, hf, hsq, hi, heq, hgain, hw⟩ :=
    opposing_symplectic_ellipsoids_schwartz d hd he (max M C)
  have hlarge : R₀ < R := by
    by_contra! hsmall
    have hbound := opposing_level_bound he hR hsmall (f.toLp 2 volume) hf
    rw [hpair] at hbound
    exact (not_lt_of_ge hbound) ((le_max_right M C).trans_lt hgain)
  have hM := le_max_left M C
  exact ⟨R, hR, hlarge, L, hL, hM.trans_lt hn, hpair, f, hf, hsq, hi, heq,
    hM.trans_lt hgain, hM.trans_lt hw⟩

#print axioms opposing_schwartz_large_level
end Flandrin
