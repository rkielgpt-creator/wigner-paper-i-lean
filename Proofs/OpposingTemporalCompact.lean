module
public import OpposingTemporalTheorem

@[expose] public section

/-!
For fixed smooth coefficients the finite bounds on the derivatives along
the branch already follow by compactness. The quantitative form is retained
separately for parameter families where uniformity of the constants matters.
-/
noncomputable section
namespace Flandrin.OpposingTemporal.Stationary
open MeasureTheory Real Set
open scoped ContDiff Interval

variable {a b R M N x w μ ρ : ℝ} {α γ : ℝ → ℝ} {φ : ℝ → ℝ → ℝ}

theorem TwoJet.bounded.mono {J : TwoJet} (h : J.bounded M w) (hm : M ≤ N) :
    J.bounded N w := ⟨h.1.trans hm,h.2.1.trans hm,h.2.2.trans hm⟩

theorem smooth.bound {f : ℝ → ℝ → ℝ} (h : smooth f) (a b R : ℝ) :
    ∃ M, ∀ x ∈ band R, ∀ w ∈ [[a,b]], (alongJet h x).bounded M w := by
  have hs : IsCompact (band R ×ˢ [[a,b]]) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C,hC⟩ := hs.exists_bound_of_continuousOn h.continuous.continuousOn
  obtain ⟨D,hD⟩ := hs.exists_bound_of_continuousOn h.right.continuous.continuousOn
  obtain ⟨E,hE⟩ := hs.exists_bound_of_continuousOn h.right.right.continuous.continuousOn
  refine ⟨max C (max D E),fun x hx w hw => ?_⟩
  have hz : (x,w) ∈ band R ×ˢ [[a,b]] := ⟨hx,hw⟩
  simp only [Real.norm_eq_abs] at hC hD hE
  exact ⟨(hC _ hz).trans (le_max_left _ _),
    (hD _ hz).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (hE _ hz).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem Model.coefficient_bounds_exist (h : Model μ ρ α γ φ) (a b R : ℝ) :
    ∃ M, 0 < M ∧ h.coefficientBounds a b M R := by
  obtain ⟨A,hA⟩ := h.smoothA'.bound a b R
  obtain ⟨C,hC⟩ := h.smoothC'.bound a b R
  obtain ⟨D,hD⟩ := h.smoothD.bound a b R
  obtain ⟨E,hE⟩ := h.smoothE.bound a b R
  obtain ⟨H,hH⟩ := h.smoothH.bound a b R
  let M := 1 + |A| + |C| + |D| + |E| + |H|
  refine ⟨M,by unfold M; positivity,fun x hx w hw =>
    ⟨(hA x hx w hw).mono ?_,(hC x hx w hw).mono ?_,(hD x hx w hw).mono ?_,
      (hE x hx w hw).mono ?_,(hH x hx w hw).mono ?_⟩⟩
  all_goals
    unfold M
    linarith only [le_abs_self A,le_abs_self C,le_abs_self D,le_abs_self E,le_abs_self H,
      abs_nonneg A,abs_nonneg C,abs_nonneg D,abs_nonneg E,abs_nonneg H]

end Flandrin.OpposingTemporal.Stationary
