module
public import OpposingGlobalXYTransportDot

@[expose] public section
noncomputable section
namespace Flandrin.OpposingGlobal
open MeasureTheory Set
open Flandrin.InverseCutoff Wigner.Opposing.Tube
open scoped ContDiff

/-- Conditional audit of the physical conclusion of Theorem 4.1.
The planar result, three local estimates, and the four-dimensional
caustic estimate remain explicit hypotheses. The choice of support
radii and dimension of the auxiliary Gaussian is made inside. -/
theorem physical_small_dimensions_from_analytic_estimates
    {ε : ℝ} (hε : 0 < ε) (hOne : OneDimensionalOpposingUniform ε)
    (hLocal : ∀ d : ℕ, 2 ≤ d → d ≤ 4 → ∀ A : ℝ, 0 < A →
      ∃ (wide narrow : ℝ) (hw : 0 < wide) (hn : 0 < narrow),
        narrow ≤ wide/2 ∧ wide ≤ A ∧
        UndampedXYUniformMaskedBound d ε (smallSquareMask ε hw) ∧
        UndampedXYUniformMaskedBound d ε (residualXMask ε hw hn) ∧
        UndampedXYUniformMaskedBound d ε (residualYMask ε hw hn))
    (hTube : ∀ j : ℕ, j ≤ 2 → ∃ δ₀ : ℝ, 0 < δ₀ ∧
      ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → tsupport χ ⊆ Icc (-δ₀) δ₀ →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
        ‖∫ p : ℝ × ℝ, tubeWeightedAction
          (globalShearFamily 4 ε (show 0 < R⁻¹ from inv_pos.mpr (zero_lt_one.trans_le hR)))
            ε R⁻¹ R j χ p‖ ≤ C) :
    ∀ d : ℕ, 1 ≤ d → d ≤ 4 → ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 0 < R,
      ‖paperCutOperator (d:=d) ε hR‖ ≤ C := by
  apply all_small_dimensions_from_one_and_high ε hOne
  intro d hd hd'
  let j := 4-d
  have hj : j ≤ 2 := by unfold j; omega
  have hj4 : d+j=4 := by unfold j; omega
  obtain ⟨δ₀,hδ₀,hbound⟩ := hTube j hj
  let δ := min δ₀ (1/(16*shearB ε))
  have hb := shearB_one_le ε
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hs : tsupport (centeredBump δ hδ : ℝ → ℝ) ⊆ Icc (-δ₀) δ₀ := by
    rw [(centeredBump δ hδ).tsupport_eq]
    intro x hx
    rw [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx
    exact abs_le.mp ((show |x| ≤ δ from hx).trans (min_le_left _ _))
  have hT : WeightedTubeBound ε hδ j :=
    hbound _ (centeredBump δ hδ).contDiff hs
  obtain ⟨wide,narrow,hw,hn,hwn,hgap,hL,hX,hY⟩ :=
    hLocal d hd hd' _ (tubeAxisGap_pos hε)
  exact opposing_uniform_from_undampedXY_and_tube (by omega : 0 < d) hj4 hj hε hδ
    (min_le_right _ _) hw hn hwn hgap hL hX hY hT

#print axioms physical_small_dimensions_from_analytic_estimates
end Flandrin.OpposingGlobal

