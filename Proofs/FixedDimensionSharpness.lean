module
public import UnitEllipsoid

@[expose] public section

/-!
# Sharp quadratic cuts in each positive dimension

The two parts of Theorem 1.2 of the integrated paper at 37937ab3.
The uniqueness quantifier below ranges over all bounded linear operators
satisfying the literal globally integrable pairings. For sharpness one can
even hold the center and the positive definite matrix fixed.
-/

namespace Flandrin
open MeasureTheory Matrix Filter Set
open scoped Matrix ComplexInnerProductSpace Topology
noncomputable section

variable {d : ℕ}

/-- The affine cut allows arbitrary null-space components of the linear
term. No norm or order hypothesis is required for uniqueness. -/
theorem psd_unique_bounded_extension
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ : Q.PosSemidef)
    (l : JIx (d+1) → ℝ) (c : ℝ) :
    let E := {x | affineEnergy Q l c x ≤ 0}
    ∃ A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1),
      representsCut E A ∧
      (∀ B : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1), representsCut E B → B = A) ∧
      IsSelfAdjoint A ∧ -1 ≤ A ∧ A ≤ 1 ∧ ‖A‖ ≤ 1 := by
  obtain ⟨A, ⟨ha, hs, hlo, hhi, hn⟩, _⟩ := psd_operator_order Q hQ l c
  exact ⟨A, ha, fun _ hb => representsCut_unique hb ha, hs, hlo, hhi, hn⟩

/-- Every real bound below one fails for a compact ellipsoid in the
prescribed dimension. The actual signed unit-state mass attains the norm. -/
theorem ellipsoid_class_sharp_fixed_dimension
    (Q : Matrix (JIx (d+1)) (JIx (d+1)) ℝ) (hQ : Q.PosDef)
    (m : JIx (d+1) → ℝ) (b : ℝ) (hb : b < 1) :
    ∃ (R : ℝ) (A : PhysicalH (d+1) →L[ℂ] PhysicalH (d+1)) (g : PhysicalH (d+1)),
      0 < R ∧ IsCompact (centeredCut Q m R) ∧ IsSelfAdjoint A ∧ b < ‖A‖ ∧ ‖A‖ < 1 ∧
      (∀ F G, (∫ x in centeredCut Q m R, wignerPhase F G x ∂phaseVolume (d+1)) = ⟪G, A F⟫) ∧
      ‖g‖ = 1 ∧
      (∫ x in centeredCut Q m R, wignerPhase g g x ∂phaseVolume (d+1)) = (‖A‖ : ℂ) := by
  obtain ⟨r, S, hr, hS, hframe⟩ := matrix_williamson Q hQ
  have hlarge : ∀ᶠ R : ℝ in atTop, b < vacuumMass r R :=
    (vacuumMass_tendsto_one r hr).eventually (Ioi_mem_nhds hb)
  obtain ⟨R, hR, hmass⟩ := ((eventually_gt_atTop (0 : ℝ)).and hlarge).exists
  obtain ⟨A, g, h⟩ := unit_ellipsoid_of_frame Q m R hR r hr S hS hframe
  have hl : b < ‖A‖ := by
    rw [h.probability, ← vacuumMass_prob r hr R hR]
    exact hmass
  exact ⟨R, A, g, hR, h.compact, h.selfadjoint, hl, h.strict, h.pairing, h.unit, h.mass⟩

#print axioms psd_unique_bounded_extension
#print axioms ellipsoid_class_sharp_fixed_dimension

end
end Flandrin
