module
public import OpposingRetainedLowCenter
public import OpposingLowActualJoin

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin.OpposingGlobal Flandrin.OpposingGlobal.Swap
open Flandrin.OpposingTemporal.Stationary.Low

def retainedRelativeCut (e c : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedCut ((p.2-center (shearB e) p.1)/(c*p.1))

def retainedLowWide (e L R l c : ℝ) (p : ℝ × ℝ) : ℝ :=
  retainedLowOuter e L R l p * (1-retainedRelativeCut e c p)

theorem retained_low_wide_measurable (e L R l c : ℝ) :
    Measurable (retainedLowWide e L R l c) := by
  have hc := retained_cut_smooth.continuous.measurable
  have hm := (retained_low_split_measurable e L R l).2
  unfold retainedLowWide retainedRelativeCut center
  fun_prop

theorem retained_low_wide_range (e L R l c : ℝ) (p : ℝ × ℝ) :
    retainedLowWide e L R l c p ∈ Icc (0:ℝ) 1 := by
  have ha := (retained_low_split_range e L R l p).2
  have hb : retainedRelativeCut e c p ∈ Icc (0:ℝ) 1 := retained_cut_range _
  exact ⟨mul_nonneg ha.1 (sub_nonneg.mpr hb.2),
    (mul_le_of_le_one_right ha.1 (sub_le_self _ hb.1)).trans ha.2⟩

/-- The relative factor is exactly the mask on the paired radial
blocks. Only its complement still needs the Cartesian far chart. -/
theorem retained_low_relative_split {e R : ℝ} {j : ℕ} {χ : ℝ → ℝ}
    (hR : 1 ≤ R) (hi : Integrable (retainedAction e R hR j χ) volume)
    (L l c : ℝ) :
    let A := retainedAction e R hR j χ
    retainedIntegral A (retainedLowOuter e L R l) =
      block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hR)) R j χ (retainedRelativeLow e R l L c) +
      retainedIntegral A (retainedLowWide e L R l c) := by
  intro A
  let m := fun p => retainedLowOuter e L R l p * retainedRelativeCut e c p
  have hm : Measurable m := by
    have hc := retained_cut_smooth.continuous.measurable
    have ha := (retained_low_split_measurable e L R l).2
    unfold m retainedRelativeCut center
    fun_prop
  have hb (p : ℝ × ℝ) : m p ∈ Icc (0:ℝ) 1 := by
    have ha := (retained_low_split_range e L R l p).2
    have hc : retainedRelativeCut e c p ∈ Icc (0:ℝ) 1 := retained_cut_range _
    exact ⟨mul_nonneg ha.1 hc.1,(mul_le_of_le_one_right ha.1 hc.2).trans ha.2⟩
  have heq : retainedIntegral A m =
      block 4 e (one_div_pos.mpr (zero_lt_one.trans_le hR)) R j χ (retainedRelativeLow e R l L c) := by
    have hQ : MeasurableSet retainedQuadrant :=
      (measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt measurable_const measurable_snd)
    have he (σ σ' : ℝ) (hs : 0 < σ) (hs' : 0 < σ') (h : σ = σ') :
        block 4 e hs R j χ (retainedRelativeLow e R l L c) =
          block 4 e hs' R j χ (retainedRelativeLow e R l L c) := by cases h; rfl
    rw [he (1/R) R⁻¹ _ (inv_pos.mpr (zero_lt_one.trans_le hR)) (one_div R),
      retainedIntegral,←integral_indicator hQ,block]
    apply integral_congr_ae
    filter_upwards with p
    by_cases hp : 0 < p.1 ∧ 0 < p.2
    · rw [indicator_of_mem (show p ∈ retainedQuadrant from hp),retainedRelativeLow,ite_eq_left hp]
      rfl
    · rw [indicator_of_notMem (show p ∉ retainedQuadrant from hp),retainedRelativeLow,ite_eq_right hp]
      exact (zero_smul ℂ (A p)).symm
  rw [← heq,←retained_integral_add (retained_integrable_mask hi hm hb)
    (retained_integrable_mask hi (retained_low_wide_measurable _ _ _ _ _) (retained_low_wide_range _ _ _ _ _))]
  apply congrArg (retainedIntegral A)
  funext p
  unfold retainedLowWide m
  ring

#print axioms retained_low_wide_measurable
#print axioms retained_low_wide_range
#print axioms retained_low_relative_split
end Wigner.Opposing.Tube
