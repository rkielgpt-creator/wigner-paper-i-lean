module
public import OpposingWideEstimate
public import OpposingWideLow

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube.Wide
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingTemporal.Stationary.Low (retainedRelativeLow)
open scoped Real ContDiff

variable {e L l c δ : ℝ} {j : ℕ} {χ : ℝ → ℝ}

theorem kernel_bounds (hL : 1 ≤ L) (hc : 0 < c) (hc' : c ≤ 1/24)
    (hsmall : 4*shearB e*l ≤ c) (hδ : δ ≤ 1/(16*shearB e))
    (hχ : ContDiff ℝ ∞ χ) (hz : ∀ x, δ < |x| → χ x = 0) :
    WideKernelBounds e L l c j χ :=
  kernel_from_normalized hL hc hc' hsmall (normalized_bounds hc hδ hχ hz)

theorem wide_localization (he : 0 < e) (hL : 1 ≤ L) (hl : 0 < l)
    (hc : 0 < c) (hc' : c ≤ 1/24) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : ContDiff ℝ ∞ χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0) :
    WideLocalization e L l c j χ :=
  wide_localization_of_kernel he hl hc hsmall hδ hj hχ.continuous hb hz
    (kernel_bounds hL hc hc' hsmall hδ hχ hz)

/-- The full larger relative detuning estimate of §6.3, uniform in R. -/
theorem wide_uniform (he : 0 < e) (hL : 1 ≤ L) (hl : 0 < l)
    (hc : 0 < c) (hc' : c ≤ 1/24) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : ContDiff ℝ ∞ χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
      ‖retainedIntegral (retainedAction e R hR j χ) (retainedLowWide e L R l c)‖ ≤ C :=
  retained_wide_from_localization he hl hc hsmall hδ hj hχ.continuous hb hz
    (wide_localization he hL hl hc hc' hsmall hδ hj hχ hb hz)

/-- The only remaining low-time contribution is the actual relatively
detuned block with the smooth center and wide branches both removed. -/
theorem retained_low_relative (he : 0 < e) (hL : 1 ≤ L) (hl : 0 < l) (hl' : l ≤ 1/2)
    (hc : 0 < c) (hc' : c ≤ 1/24) (hsmall : 4*shearB e*l ≤ c)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : ContDiff ℝ ∞ χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, ∀ hR : 1 ≤ R,
      ‖retainedIntegral (retainedAction e R hR j χ) (retainedLow R l) -
        block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hR)) R j χ
          (retainedRelativeLow e R l L c)‖ ≤ C :=
  retained_low_from_normalized he hL hl hl' hc hc' hsmall hδ hj hχ.continuous hb hz
    (normalized_bounds hc hδ hχ hz)

#print axioms kernel_bounds
#print axioms wide_localization
#print axioms wide_uniform
#print axioms retained_low_relative
end Wigner.Opposing.Tube.Wide
