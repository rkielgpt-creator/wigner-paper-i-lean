module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import ChordContour
public import Mathlib.Analysis.Calculus.ParametricCircleIntegral

@[expose] public section

/-!
# Differentiation of the normalized chord contour moments

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the planar
chapter team's argument in `research/manuscript/planar/strip.tex` lines
99-107 at 917b7d15a144a88635255775a3778744661b182d. We differentiate in
the projection variable at fixed direction. Compactness supplies the
local bound for differentiation from pointwise nonvanishing.
-/

open Set Metric Filter
noncomputable section
namespace Wigner.Strip.Chord

variable {V : Set ℂ} {r R : ℝ} {X Y : ℂ → ℂ} {x : ℂ}

private lemma circleMoment_hasDerivAt (hR : 0 ≤ R)
    (hX : ContinuousOn X (sphere 0 R)) (hY : ContinuousOn Y (sphere 0 R))
    (hdX : ContinuousOn (deriv X) (sphere 0 R)) (hsep : ∀ w ∈ sphere 0 R, X w - x ≠ 0)
    (j : ℕ) :
    HasDerivAt (fun y => circleIntegral (momentIntegrand X Y j y) 0 R)
      (circleIntegral (fun w => Y w ^ j * deriv X w / (X w - x) ^ 2) 0 R) x := by
  have hdist : ContinuousOn (fun w => ‖X w - x‖) (sphere 0 R) :=
    (hX.fun_sub continuousOn_const).norm
  obtain ⟨a, ha, hmin⟩ := (isCompact_sphere 0 R).exists_isMinOn
    ⟨_, circleMap_mem_sphere 0 hR 0⟩ hdist
  let δ := ‖X a - x‖ / 2
  have hδ : 0 < δ := half_pos (norm_pos_iff.mpr (hsep a ha))
  have hgap (w : ℂ) (hw : w ∈ sphere 0 R) (y : ℂ) (hy : y ∈ ball x δ) :
      δ ≤ ‖X w - y‖ := by
    have h := norm_sub_norm_le (X w - x) (X w - y)
    rw [sub_sub_sub_cancel_left] at h
    rw [mem_ball, dist_eq_norm] at hy
    have hm : ‖X a - x‖ ≤ ‖X w - x‖ := hmin hw
    unfold δ at *
    linarith
  have hn (w : ℂ) (hw : w ∈ sphere 0 R) (y : ℂ) (hy : y ∈ ball x δ) :
      X w - y ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hgap w hw y hy))
  let A (w : ℂ) := Y w ^ j * deriv X w
  have hA : ContinuousOn A (sphere 0 R) := (hY.pow j).mul hdX
  have hD : ContinuousOn (fun w => A w / (X w - x) ^ 2) (sphere 0 R) :=
    hA.div ((hX.sub continuousOn_const).pow 2) (fun w hw => pow_ne_zero _ (hsep w hw))
  refine (hasDerivAt_circleIntegral_of_dominated_loc_of_deriv_le
    (F := momentIntegrand X Y j) (F' := fun y w => A w / (X w - y) ^ 2)
    (bound := fun w => ‖A w‖ / δ ^ 2) (ball_mem_nhds x hδ) ?_
    ((momentIntegrand_continuousOn hX hY hdX hsep j).circleIntegrable hR)
    (hD.comp_continuous (continuous_circleMap 0 R) (circleMap_mem_sphere 0 hR)).aestronglyMeasurable
    ?_ ((hA.norm.div_const _).circleIntegrable hR) ?_).2
  · refine eventually_of_mem (ball_mem_nhds x hδ) fun y hy => ?_
    have hc := momentIntegrand_continuousOn hX hY hdX (fun w hw => hn w hw y hy) j
    exact (hc.comp_continuous (continuous_circleMap 0 R)
      (circleMap_mem_sphere 0 hR)).aestronglyMeasurable
  · rw [abs_of_nonneg hR]
    intro w hw y hy
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hδ.le (hgap w hw y hy) 2)
  · rw [abs_of_nonneg hR]
    intro w hw y hy
    simpa using! (hasDerivAt_const y (A w)).div ((hasDerivAt_id' y).const_sub (X w)) (hn w hw y hy)

/-- The derivative in x has the same normalization and orientations, with
the denominator squared. This works for each power and includes x-values
where interior roots coalesce. -/
theorem annulusMoment_hasDerivAt (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hX : ContinuousOn X (sphere 0 r ∪ sphere 0 R))
    (hY : ContinuousOn Y (sphere 0 r ∪ sphere 0 R))
    (hdX : ContinuousOn (deriv X) (sphere 0 r ∪ sphere 0 R))
    (hsep : ∀ w ∈ sphere 0 r ∪ sphere 0 R, X w - x ≠ 0) (j : ℕ) :
    HasDerivAt (annulusMoment r R X Y j)
      ((2 * Real.pi * Complex.I : ℂ)⁻¹ •
        (circleIntegral (fun w => Y w ^ j * deriv X w / (X w - x) ^ 2) 0 R -
         circleIntegral (fun w => Y w ^ j * deriv X w / (X w - x) ^ 2) 0 r)) x := by
  have houter := circleMoment_hasDerivAt hR (hX.mono subset_union_right)
    (hY.mono subset_union_right) (hdX.mono subset_union_right)
    (fun w hw => hsep w (Or.inr hw)) j
  have hinner := circleMoment_hasDerivAt hr (hX.mono subset_union_left)
    (hY.mono subset_union_left) (hdX.mono subset_union_left)
    (fun w hw => hsep w (Or.inl hw)) j
  exact (houter.fun_sub hinner).const_smul (2 * Real.pi * Complex.I : ℂ)⁻¹

/-- Slice holomorphy requires only separation from the two boundary images. -/
theorem annulusMoment_differentiableOn (hr : 0 ≤ r) (hR : 0 ≤ R)
    (hX : ContinuousOn X (sphere 0 r ∪ sphere 0 R))
    (hY : ContinuousOn Y (sphere 0 r ∪ sphere 0 R))
    (hdX : ContinuousOn (deriv X) (sphere 0 r ∪ sphere 0 R))
    (hsep : ∀ x ∈ V, ∀ w ∈ sphere 0 r ∪ sphere 0 R, X w - x ≠ 0)
    (j : ℕ) : DifferentiableOn ℂ (annulusMoment r R X Y j) V :=
  fun x hx =>
    (annulusMoment_hasDerivAt hr hR hX hY hdX (hsep x hx) j).differentiableAt.differentiableWithinAt

end Wigner.Strip.Chord
