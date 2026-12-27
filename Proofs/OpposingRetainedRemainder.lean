module
public import OpposingRetainedFar

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal
open scoped Real

def retainedAllowance (e l : ℝ) : ℝ :=
  2 * fixedTubeWeightConstant e 1 1 * (3 + 2 * shearB e)^2 * π +
    Tail.allowance e 1 (1/2) l

theorem retained_allowance_nonneg (e : ℝ) {l : ℝ} (hl : 0 < l) :
    0 ≤ retainedAllowance e l := by
  have hw := fixedTubeWeightConstant_nonneg e 1 1
  have hn := Tail.allowance_nonneg (a:=1/2) e zero_le_one hl
  unfold retainedAllowance
  positivity

/-- Uniform physical remainder outside the actual dyadic selection.
The full operator is the low term plus the detuning core plus all
remaining bands, up to a uniformly bounded operator. -/
theorem retained_remainder_bound {e L R l δ : ℝ} {n N K j : ℕ} {χ : ℝ → ℝ}
    (he : 0 < e) (hL : 4*Real.sqrt (shearB e) ≤ L) (hR : 1 ≤ R)
    (hl : 0 < l) (hl' : l ≤ 1/2) (hs : RetainedScales n R N K)
    (hδ : δ ≤ 1/(16*shearB e)) (hj : j ≤ 2) (hχ : Continuous χ)
    (hb : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) (hz : ∀ x, δ < |x| → χ x = 0) :
    let A := retainedAction e R hR j χ
    ‖(∫ p in retainedQuadrant, A p) -
      (retainedIntegral A (retainedLow R l) + retainedIntegral A (retainedNear e L R l N) +
        retainedIntegral A (retainedFar e L R l N K))‖ ≤ retainedAllowance e l := by
  intro A
  have hi : Integrable A volume := weightedPhysicalTube_integrable_four (R:=R) χ he
    (inv_pos.mpr (zero_lt_one.trans_le hR)) (inv_le_one_of_one_le₀ hR) hδ hj hχ hb hz
  let m := retainedWindow e L R l N K
  have hm : Measurable m := (retained_window_measurable e L R l N K).2.2.2
  have hmb (p : ℝ × ℝ) : m p ∈ Icc (0:ℝ) 1 := (retained_window_range hl hl' e L R N K p).2.2.2
  have him := retained_integrable_mask hi hm hmb
  let r (p : ℝ × ℝ) := (1:ℂ) - (m p:ℂ)
  have hr : Measurable r := measurable_const.sub (Complex.continuous_ofReal.measurable.comp hm)
  have hrb (p : ℝ × ℝ) : ‖r p‖ ≤ 1 := by
    unfold r
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (hmb p).2)]
    exact sub_le_self _ (hmb p).1
  have hrz (p : ℝ × ℝ) (hp : p ∈ criticalRegion e R (1/2) l) : r p = 0 := by
    unfold r m
    rw [retained_window_plateau hL hR hl hs hp,Complex.ofReal_one,sub_self]
  have hd (p : ℝ × ℝ) : A p - retainedMasked A m p = r p • A p := by
    exact ((sub_smul (1:ℂ) (m p:ℂ) (A p)).trans
      (congrArg (· - _) (one_smul ℂ (A p)))).symm
  rw [← retained_window_integral hi hl hl' e L R N K]
  change ‖(∫ p in retainedQuadrant, A p) - ∫ p in retainedQuadrant, retainedMasked A m p‖ ≤ _
  rw [← integral_sub hi.integrableOn him.integrableOn]
  simp_rw [hd]
  exact mask_remainder_uniform χ he hR hδ hj hχ hb hz (by norm_num) hl r hr hrb hrz

#print axioms retained_allowance_nonneg
#print axioms retained_remainder_bound
end Wigner.Opposing.Tube
