module
public import OpposingTemporalUniform

@[expose] public section

/-!
Elementary tests for an enlarged rectangle to contain the critical
points. Both endpoint tests concern explicit functions of (z,w), so
they do not require access to the implicit root.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open Flandrin.OpposingCutoff Flandrin.OpposingByParts
open scoped ContDiff Interval
attribute [local instance] Measure.Subtype.measureSpace

variable {a b c d z₀ z₁ c' d' z₀' z₁' μ M ε N D C B G T R p L ρ : ℝ}
    {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ} {H : ℝ → ℝ → ℝ → ℂ}

structure Enlargement (α γ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (ρ a b c d z₀ z₁ R : ℝ) : Prop where
  left : ∀ w ∈ [[a,b]], R+1 ≤ reduced α γ φ ρ z₀ w
  right : ∀ w ∈ [[a,b]], reduced α γ φ ρ z₁ w ≤ -(R+1)
  energy : ∀ z ∈ Icc z₀ z₁, ∀ w ∈ [[a,b]], energyCoord α γ ρ z w ∈ Icc c d

theorem Enlargement.contains (h : Model μ ρ α γ φ)
    (he : Enlargement α γ φ ρ a b c d z₀ z₁ R) :
    ∀ x ∈ band R, ∀ w ∈ [[a,b]], h.center x w ∈ box c d z₀ z₁ := by
  intro x hx w hw
  have ha : StrictAnti (fun z => reduced α γ φ ρ z w) :=
    strictAnti_of_deriv_neg fun z => (h.reduced_slope z w).trans_lt (neg_neg_of_pos (half_pos h.pos))
  have hv : reduced α γ φ ρ (h.z x w) w = x := (h.solves w).2.1 x
  have hz : h.z x w ∈ Icc z₀ z₁ := by
    constructor
    · by_contra! hl
      exact (not_lt_of_ge (hv.trans_le (hx.2.trans (he.left w hw)))) (ha hl)
    · by_contra! hr
      exact (not_lt_of_ge ((he.right w hw).trans (hx.1.trans_eq hv.symm))) (ha hr)
  exact ⟨hz,he.energy _ hz _ hw⟩

theorem Enlargement.exists_for (h : Model μ ρ α γ φ) (a b c d z₀ z₁ R : ℝ) :
    ∃ c' d' z₀' z₁', box c d z₀ z₁ ⊆ box c' d' z₀' z₁' ∧
      Enlargement α γ φ ρ a b c' d' z₀' z₁' R := by
  have hleft : Continuous (h.z (R+1)) := (h.smooth_z_slice _).continuous
  have hright : Continuous (h.z (-(R+1))) := (h.smooth_z_slice _).continuous
  obtain ⟨A,hA⟩ := (isCompact_uIcc (a:=a) (b:=b)).exists_bound_of_continuousOn
    hleft.continuousOn
  obtain ⟨B,hB⟩ := (isCompact_uIcc (a:=a) (b:=b)).exists_bound_of_continuousOn
    hright.continuousOn
  let l := min z₀ (-A)
  let r := max z₁ B
  have hs : IsCompact (Icc l r ×ˢ [[a,b]]) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn h.energy_smooth.continuous.continuousOn
  have ha (w : ℝ) : StrictAnti (fun z => reduced α γ φ ρ z w) :=
    strictAnti_of_deriv_neg fun z => (h.reduced_slope z w).trans_lt (neg_neg_of_pos (half_pos h.pos))
  refine ⟨min c (-C),max d C,l,r,prod_mono (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
    (Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)),?_,?_,?_⟩
  · intro w hw
    have hz := (abs_le.mp (show |h.z (R+1) w| ≤ A by simpa using hA w hw)).1
    exact ((h.solves w).2.1 (R+1)).symm.trans_le ((ha w).antitone ((min_le_right _ _).trans hz))
  · intro w hw
    have hz := (abs_le.mp (show |h.z (-(R+1)) w| ≤ B by simpa using hB w hw)).2
    exact ((ha w).antitone (hz.trans (le_max_right _ _))).trans_eq ((h.solves w).2.1 (-(R+1)))
  · intro z hz w hw
    obtain ⟨h₁,h₂⟩ := abs_le.mp (show |energyCoord α γ ρ z w| ≤ C by
      simpa only [Function.uncurry_apply_pair,Real.norm_eq_abs] using hC (z,w) ⟨hz,hw⟩)
    exact ⟨(min_le_right _ _).trans h₁,h₂.trans (le_max_right _ _)⟩

end Flandrin.OpposingTemporal.Stationary
