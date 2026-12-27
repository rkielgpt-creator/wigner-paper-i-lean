module
public import OpposingWideReduction
public import OpposingRetainedLowCenterBound

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingTemporal.Stationary.Low

/-- Remove both the low center and the Cartesian wide branch. The
remaining operator is precisely the relative low block. -/
theorem retained_low_from_localization {e L l c δ : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (he : 0 < e) (hL : 0 < L) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hc : 0 < c) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0)
    (hloc : WideLocalization e L l c j χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
      ‖retainedIntegral (retainedAction e R hR j χ) (retainedLow R l) -
        block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hR)) R j χ
          (retainedRelativeLow e R l L c)‖ ≤ C := by
  obtain ⟨M,hM,hm⟩ := retained_low_core_uniform he hL
  obtain ⟨D,hD,hd⟩ := retained_wide_from_localization he hl hc hsmall hδ hj hχ hb hz hloc
  refine ⟨M+D,add_nonneg hM hD,?_⟩
  intro R hR
  have hi : Integrable (retainedAction e R hR j χ) volume :=
    weightedPhysicalTube_integrable_four (R:=R) χ he (inv_pos.mpr (zero_lt_one.trans_le hR))
      (inv_le_one_of_one_le₀ hR) hδ hj hχ hb hz
  rw [retained_low_integral_split hi e L R l,retained_low_relative_split hR hi L l c,
    add_sub_assoc,add_sub_cancel_left]
  exact (norm_add_le _ _).trans (add_le_add (hm hR hl hl' hδ hj hχ hb hz) (hd R hR))

#print axioms retained_low_from_localization
end Wigner.Opposing.Tube
