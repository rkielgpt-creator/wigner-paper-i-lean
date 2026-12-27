module
public import OpposingWideNormalized
public import OpposingWideOperator
public import OpposingWideConclusion

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingTemporal.Stationary.Low

/-- Remove both the low center and the Cartesian wide branch. The
remaining operator is precisely the relative low block. -/
theorem retained_low_from_normalized {e L l c δ : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (he : 0 < e) (hL : 1 ≤ L) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hc : 0 < c) (hc' : c ≤ 1/24) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0)
    (hnorm : Wide.NormalizedBounds e L l c j χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
      ‖retainedIntegral (retainedAction e R hR j χ) (retainedLow R l) -
        block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hR)) R j χ
          (retainedRelativeLow e R l L c)‖ ≤ C := by
  have hk := Wide.kernel_from_normalized hL hc hc' hsmall hnorm
  have hloc := wide_localization_of_kernel he hl hc hsmall hδ hj hχ hb hz hk
  exact retained_low_from_localization he (zero_lt_one.trans_le hL) hl hl' hc hsmall hδ hj hχ hb hz hloc

#print axioms retained_low_from_normalized
end Wigner.Opposing.Tube
