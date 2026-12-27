module
public import ShearVacuumSliceBound
@[expose] public section
/-! Precise remaining odd-kernel inputs for the physical upper bound. -/
noncomputable section
namespace Flandrin.InverseCutoff
open MeasureTheory Complex Filter FixedCount OpposingGlobal Wigner.Opposing.Tube Set
open scoped Real ContDiff
variable {d : ℕ} {ε w q : ℝ}

structure OddBounds (d : ℕ) (ε w q : ℝ) : Prop where
  square : finiteControl d ε (oddLeg w) (oddLeg w)
  central : ∀ flip : Bool, LineEstimate d ε flip (evenLeg w) (oddLeg w)
  strips : ∀ flip : Bool, LineEstimate d ε flip (outside w) (oddLeg q)

theorem inside_regular (hw : 0 < w) : regularLeg (inside w) := by
  intro R hR n j
  rw [inside_add]
  exact (evenLeg_regular w R hR n j).add (oddLeg_regular hw R hR n j)

theorem finite_square (hw : 0 < w) (hs : (2+ε^2)*w ≤ 1) (h : OddBounds d ε w q) :
    finiteControl d ε (inside w) (inside w) := by
  have he := LegCost.exists_even d w
  apply combine_right (inside_regular hw) hw
  · apply combine_left (evenLeg_regular w) hw
    · exact integrated_line he (evenLeg_regular w) (line_even d _ false hw hs)
    · exact integrated_line he (oddLeg_regular hw) (h.central true)
  · apply combine_left (oddLeg_regular hw) hw
    · exact integrated_line he (oddLeg_regular hw) (h.central false)
    · exact h.square

theorem local_from_odd (hd : 2 ≤ d) (hε : 0 < ε) (hw : 0 < w) (hq : 0 < q)
    (hqw : q ≤ w/2) (hs : (2+ε^2)*w ≤ 1) (h : OddBounds d ε w q) :
    UndampedXYUniformMaskedBound d ε (smallSquareMask ε hw) ∧
    UndampedXYUniformMaskedBound d ε (residualXMask ε hw hq) ∧
    UndampedXYUniformMaskedBound d ε (residualYMask ε hw hq) := by
  have ha : (2+ε^2)*q ≤ 1 :=
    (mul_le_mul_of_nonneg_left (by linarith : q ≤ w) (by positivity)).trans hs
  obtain ⟨B,hB⟩ := LegCost.exists_outside hd hw
  apply local_from_finite hε hw hq (finite_square hw hs h)
  · apply combine_right (outside_regular w) hq
    · exact integrated_line hB (evenLeg_regular q) (line_even d _ false hq ha)
    · exact integrated_line hB (oddLeg_regular hq) (h.strips false)
  · apply combine_left (outside_regular w) hq
    · exact integrated_line hB (evenLeg_regular q) (line_even d _ true hq ha)
    · exact integrated_line hB (oddLeg_regular hq) (h.strips true)

theorem physical_small_dimensions_from_odd
    {ε : ℝ} (hε : 0 < ε) (hOne : OneDimensionalOpposingUniform ε)
    (hLocal : ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ A : ℝ, 0 < A →
      ∃ w q : ℝ, 0 < w ∧ 0 < q ∧ q ≤ w/2 ∧ w ≤ A ∧ OddBounds d ε w q)
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  refine physical_small_dimensions_from_analytic_estimates hε hOne ?_ hTube
  intro d hd hd' A hA
  have hp : 0 < 2+ε^2 := by positivity
  obtain ⟨w,q,hw,hq,hqw,hW,h⟩ :=
    hLocal d hd hd' (min A (1/(2+ε^2))) (by positivity)
  obtain ⟨hW₁,hW₂⟩ := le_min_iff.mp hW
  exact ⟨w,q,hw,hq,hqw,hW₁,local_from_odd hd hε hw hq hqw ((le_div_iff₀' hp).mp hW₂) h⟩

#print axioms physical_small_dimensions_from_odd
#print axioms local_from_odd
end Flandrin.InverseCutoff
