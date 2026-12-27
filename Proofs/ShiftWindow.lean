module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

/-! A C¹ time change equal to the identity on the integration window
and taking all real times into a slightly larger fixed window. -/

noncomputable section
namespace Flandrin.Graph
open MeasureTheory Set
open scoped Interval

def windowSlope (t : ℝ) := max 0 (min 1 (5-|t|))
def windowTime (t : ℝ) := ∫ s in (0:ℝ)..t, windowSlope s

theorem windowSlope_cont : Continuous windowSlope := by
  unfold windowSlope
  fun_prop

theorem windowSlope_bound (t : ℝ) : ‖windowSlope t‖ ≤ 1 := by
  rw [windowSlope,Real.norm_eq_abs,abs_of_nonneg (le_max_left _ _)]
  exact max_le zero_le_one (min_le_left _ _)

theorem windowTime_deriv (t : ℝ) : HasDerivAt windowTime (windowSlope t) t :=
  intervalIntegral.integral_hasDerivAt_right (windowSlope_cont.intervalIntegrable _ _)
    (windowSlope_cont.stronglyMeasurableAtFilter _ _) windowSlope_cont.continuousAt

theorem windowTime_cont : Continuous windowTime :=
  continuous_iff_continuousAt.mpr fun t => (windowTime_deriv t).continuousAt

private theorem abs_of_window {t s : ℝ} (hs : s ∈ [[(0:ℝ),t]]) : |s| ≤ |t| := by
  have h₁ := le_abs_self t
  have h₂ := neg_abs_le t
  exact abs_le.mpr ⟨(le_min (neg_nonpos.mpr (abs_nonneg _)) h₂).trans hs.1,
    hs.2.trans (max_le (abs_nonneg _) h₁)⟩

theorem windowTime_eq {t : ℝ} (ht : t ∈ Icc (-4:ℝ) 4) : windowTime t = t := by
  have he : windowTime t = ∫ _ in (0:ℝ)..t, (1:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    have h := (abs_of_window hs).trans (abs_le.mpr ht)
    dsimp only [windowSlope]
    rw [min_eq_left (by linarith),max_eq_right zero_le_one]
  simp [he]

private theorem windowTime_zero {a b : ℝ} (h : ∀ s ∈ [[a,b]], 5 ≤ |s|) :
    windowTime a = windowTime b := by
  have he : (∫ s in a..b, windowSlope s) = ∫ _ in a..b, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro s hs
    exact max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr (h s hs)))
  have h' := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (windowSlope_cont.intervalIntegrable (0:ℝ) a) (windowSlope_cont.intervalIntegrable a b)
  simpa [he,windowTime] using h'

theorem windowTime_mem (t : ℝ) : windowTime t ∈ Icc (-5:ℝ) 5 := by
  have small (s : ℝ) (hs : |s| ≤ 5) : windowTime s ∈ Icc (-5:ℝ) 5 := by
    have he := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0:ℝ)) (b := s) (f := windowSlope) (fun t _ => windowSlope_bound t)
    rw [Real.norm_eq_abs,sub_zero,one_mul] at he
    exact abs_le.mp (he.trans hs)
  rcases le_or_gt t (-5) with ht | ht
  · rw [windowTime_zero (a := t) (b := -5) (by
      rw [uIcc_of_le ht]
      exact fun s hs => (by linarith [hs.2,neg_le_abs s]))]
    exact small _ (by norm_num)
  rcases le_or_gt t 5 with ht' | ht'
  · exact small _ (abs_le.mpr ⟨ht.le,ht'⟩)
  rw [← windowTime_zero (a := 5) (b := t) (by
    rw [uIcc_of_le ht'.le]
    exact fun s hs => hs.1.trans (le_abs_self s))]
  exact small _ (by norm_num)

#print axioms windowTime_deriv
#print axioms windowTime_eq
#print axioms windowTime_mem
end Flandrin.Graph
