module
public import OpposingTemporalCapture

@[expose] public section

/-!
For fixed phases the constants in the graph bounds exist by compactness
before solving the critical equations. The bounds remain quantitative
for parameter families when the corresponding derivative bounds are
taken uniformly.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

variable {D M z w μ ρ : ℝ} {f : ℝ → ℝ → ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem bounded₂.mono (h : bounded₂ D f z w) (hD : D ≤ M) : bounded₂ M f z w :=
  ⟨h.1.trans hD,h.2.1.trans hD,h.2.2.trans hD⟩

theorem smooth.bound₂ (hf : smooth f) (a b z₀ z₁ : ℝ) :
    ∃ D, ∀ z ∈ Icc z₀ z₁, ∀ w ∈ [[a,b]], bounded₂ D f z w := by
  have hs : IsCompact (Icc z₀ z₁ ×ˢ [[a,b]]) := isCompact_Icc.prod isCompact_uIcc
  have hd := hf.fderiv_right (m:=∞) (by simp)
  have hd' := hd.fderiv_right (m:=∞) (by simp)
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuousOn hf.continuous.continuousOn
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hd.continuous.continuousOn
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn hd'.continuous.continuousOn
  refine ⟨max A (max B C),fun z hz w hw => ?_⟩
  have ht : (z,w) ∈ Icc z₀ z₁ ×ˢ [[a,b]] := ⟨hz,hw⟩
  unfold bounded₂
  rw [← Real.norm_eq_abs]
  exact ⟨(hA _ ht).trans (le_max_left _ _),
    (hB _ ht).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hC _ ht).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem Model.graph_bounds_exist (h : Model μ ρ α γ φ) (a b z₀ z₁ : ℝ) :
    ∃ D, 0 ≤ D ∧ ∀ z ∈ Icc z₀ z₁, ∀ w ∈ [[a,b]], graphBounds α γ φ ρ D z w := by
  have ha : smooth (atA α) := (smooth_deriv h.smoothA).comp contDiff_fst
  have hc : smooth (atA γ) := (smooth_deriv h.smoothC).comp contDiff_fst
  obtain ⟨P,hP⟩ := h.reduced_smooth.bound₂ a b z₀ z₁
  obtain ⟨U,hU⟩ := h.energy_smooth.bound₂ a b z₀ z₁
  obtain ⟨A,hA⟩ := ha.bound₂ a b z₀ z₁
  obtain ⟨C,hC⟩ := hc.bound₂ a b z₀ z₁
  obtain ⟨D,hD⟩ := h.atD_smooth.bound₂ a b z₀ z₁
  obtain ⟨E,hE⟩ := h.atE_smooth.bound₂ a b z₀ z₁
  obtain ⟨H,hH⟩ := h.atH_smooth.bound₂ a b z₀ z₁
  let M := |P|+|U|+|A|+|C|+|D|+|E|+|H|
  refine ⟨M,by unfold M; positivity,fun z hz w hw =>
    ⟨(hP z hz w hw).mono ?_,(hU z hz w hw).mono ?_,(hA z hz w hw).mono ?_,
      (hC z hz w hw).mono ?_,(hD z hz w hw).mono ?_,(hE z hz w hw).mono ?_,
      (hH z hz w hw).mono ?_⟩⟩
  all_goals
    unfold M
    linarith only [le_abs_self P,le_abs_self U,le_abs_self A,le_abs_self C,
      le_abs_self D,le_abs_self E,le_abs_self H,abs_nonneg P,abs_nonneg U,
      abs_nonneg A,abs_nonneg C,abs_nonneg D,abs_nonneg E,abs_nonneg H]

end Flandrin.OpposingTemporal.Stationary
