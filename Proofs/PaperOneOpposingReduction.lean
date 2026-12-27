module
public import OpposingWindowReduction
public import OpposingRetainedConclusion
public import WignerSteinStreetActualModeEstimateDot
public import WignerSupplementActualOneAxisLineEstimateDot
public import PaperOneScalarConvexUniformJoinDot
public import OpposingCutScalarTransportDot
public import SupplementGraphStripOdd

@[expose] public section
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open scoped Real ContDiff

/-- The planar estimate applies to the physical one-dimensional lens for every
real shear, without a bound supplied by the caller. -/
theorem uniform_in_one_dimension (ε : ℝ) : OneDimensionalOpposingUniform ε :=
  oneDimensionalOpposingUniform_from_scalar_convex_dot
    Wigner.PaperOneSpectral.common_uniform_scalar_convex_bound_dot ε

theorem upper_from_local_and_tube
    {ε : ℝ} (hε : 0 < ε)
    (hAxis : ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ flip : Bool, Graph.ScalarOddLine d ε flip)
    (hSquare : ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ A : ℝ, 0 < A →
      ∃ w : ℝ, 0 < w ∧ w ≤ A ∧ finiteControl d ε (oddLeg w) (oddLeg w))
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  exact physical_small_dimensions_from_odd hε (uniform_in_one_dimension ε)
    (fun d h₂ h₄ => Graph.odd_bounds (by omega) (hAxis d h₂ h₄) (hSquare d h₂ h₄)) hTube

/-- For every positive shear the planar estimate and both singular
integral estimates are supplied by the preceding proofs. Only the
positive-quadrant caustic estimate with normalized cutoffs remains. -/
theorem upper_from_positive_quadrant
    {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2}, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  apply physical_from_mode_and_positive_quadrant hε (uniform_in_one_dimension ε) _
    (Graph.MatrixStreet.actualModeEstimate_positive_dot ε hε).scalar hTube
  intro d _ _ flip
  apply Wigner.SupplementLine.actualScalarOddLine_nonzero_dot
  cases flip <;> simp [Graph.signedShear, ne_of_gt hε]

/-- The contribution of 0 < τ ≤ 2/R is bounded uniformly. -/
theorem upper_from_long_times
    {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in Ioi (2*R⁻¹) ×ˢ Ioi (0:ℝ), tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  exact upper_from_positive_quadrant hε (positive_quadrant_from_long_times hε hTube)

/-- The full positive-shear conclusion after the short-time, high-frequency
and large-detuning contributions have been estimated. -/
theorem upper_from_critical_region
    {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in criticalRegion ε R a c, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  exact upper_from_long_times hε (long_times_from_critical hε hTube)

/-- A smooth partition suffices in place of the sharply bounded region. -/
theorem upper_from_smooth_window
    {ε : ℝ} (hε : 0 < ε)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ a c C : ℝ, 0 < a ∧ 0 < c ∧ 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p in {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2},
            (smoothWindow ε R a c p : ℂ) • tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  exact upper_from_positive_quadrant hε (quadrant_from_smooth hε hTube)

/-- The low-frequency contribution and the remaining middle and exterior
energy terms suffice. The center and both unequal-energy orders have
already been estimated in the physical operator norm. -/
theorem upper_from_residual {ε : ℝ} (hε : 0 < ε)
    (hResidual : ∀ n j : ℕ, j ≤ 2 →
      ∃ l L E₀ E₁ C₁ C₀ ρ η δ₀ : ℝ,
        0 < l ∧ l ≤ 1/2 ∧ 64*Real.sqrt (shearB ε) ≤ L*l ∧
        0 < E₀ ∧ E₀ < E₁ ∧ C₁ < C₀ ∧ 0 ≤ ρ ∧ ρ ≤ 1/4 ∧
        ρ ≤ separatedSlopeLowerDot l/2 ∧ 0 < η ∧ 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        (∀ u, 0 ≤ χ u ∧ χ u ≤ 1) →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ∃ N K : ℕ, RetainedScales n R N K ∧ ∀ T : PhysOp 4,
          RetainedSelectionRealization ε L R l j χ n N K
            (retainedEnergyResidual E₀ E₁ C₁ C₀ ρ η) T →
          ‖retainedIntegral (retainedAction ε R hR j χ) (retainedLow R l) + T‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  exact upper_from_positive_quadrant hε (quadrant_from_residual hε hResidual)

#check uniform_in_one_dimension
#print axioms uniform_in_one_dimension
#check upper_from_local_and_tube
#print axioms upper_from_local_and_tube
#check upper_from_positive_quadrant
#print axioms upper_from_positive_quadrant
#check upper_from_long_times
#print axioms upper_from_long_times
#check upper_from_critical_region
#print axioms upper_from_critical_region
#check upper_from_smooth_window
#print axioms upper_from_smooth_window
#check upper_from_residual
#print axioms upper_from_residual
end Flandrin.InverseCutoff
