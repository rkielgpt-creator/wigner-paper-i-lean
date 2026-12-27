module
public import ChordUniform
public import Mathlib.Analysis.Complex.AbsMax

@[expose] public section

/-!
# An annular bound for the second divided difference

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team, following the bounded
planar team's `research/manuscript/planar/strip.tex` at 5c22cd01, lines 91-115.
For given unit-circle nodes, including a repeated node, the maximum modulus
principle controls the remainder after two divisions. The complex root count
for general projections in the manuscript is a separate question.
-/

open Set Metric
noncomputable section
namespace Wigner.Strip.Chord

variable {r R ε : ℝ} {u v : ℂ} {E : ℂ → ℂ}

/-- The two rims suffice, since they contain the frontier of the closed annulus. -/
lemma ringRegion_norm_le (hE : AnalyticOnNhd ℂ E (ringRegion r R))
    (hε : ∀ w ∈ rims r R, ‖E w‖ ≤ ε) :
    ∀ w ∈ ringRegion r R, ‖E w‖ ≤ ε := by
  have hb : Bornology.IsBounded (ringRegion r R) :=
    isBounded_closedBall.subset sdiff_subset
  have hc : IsClosed (ringRegion r R) := isClosed_closedBall.sdiff isOpen_ball
  intro w hw
  refine Complex.norm_le_of_forall_mem_frontier_norm_le hb
    (hc.diffContOnCl_iff.mpr hE.differentiableOn) (fun z hz => hε z ?_) (subset_closure hw)
  rcases frontier_inter_subset (closedBall (0 : ℂ) R) (ball 0 r)ᶜ hz with h | h
  · exact Or.inr (frontier_closedBall_subset_sphere h.1)
  · exact Or.inl (frontier_ball_subset_sphere (by simpa only [frontier_compl] using h.2))

private lemma rim_gap (hu : ‖u‖ = 1) {w : ℂ} (hw : w ∈ rims r R) :
    min (1 - r) (R - 1) ≤ ‖w - u‖ := by
  simp [rims] at hw
  rcases hw with hw | hw
  · apply (min_le_left _ _).trans
    simpa only [hu, hw, norm_sub_rev u w] using norm_sub_norm_le u w
  · apply (min_le_right _ _).trans
    simpa only [hu, hw] using norm_sub_norm_le w u

/-- One division costs twice the reciprocal of the distance to the nearer rim. -/
lemma annular_dslope (hr : r < 1) (hR : 1 < R) (hu : ‖u‖ = 1)
    (hE : AnalyticOnNhd ℂ E (ringRegion r R)) (hε : ∀ w ∈ rims r R, ‖E w‖ ≤ ε) :
    ∀ w ∈ ringRegion r R, ‖dslope E u w‖ ≤ 2 / min (1 - r) (R - 1) * ε := by
  have hi : r < ‖u‖ ∧ ‖u‖ < R := by rw [hu]; exact ⟨hr, hR⟩
  have hb := ringRegion_norm_le hE hε u (mem_of_mem_nhds (ring_nhds hi))
  have hd : 0 < min (1 - r) (R - 1) := lt_min (sub_pos.mpr hr) (sub_pos.mpr hR)
  apply ringRegion_norm_le (hE.dslope u)
  intro w hw
  have hnum : ‖E w - E u‖ ≤ 2 * ε := by
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hε w hw) hb)
  rw [dslope_of_ne E (boundary_ne hi hw), slope_def_field, norm_div, div_mul_eq_mul_div]
  exact div_le_div₀ ((norm_nonneg _).trans hnum) hnum hd (rim_gap hu hw)

/-- Uniform in both nodes, even as they coalesce. -/
def remainderConst (r R : ℝ) : ℝ := (2 / min (1 - r) (R - 1)) ^ 2

lemma remainderConst_pos (hr : r < 1) (hR : 1 < R) : 0 < remainderConst r R :=
  pow_pos (div_pos zero_lt_two (lt_min (sub_pos.mpr hr) (sub_pos.mpr hR))) 2

theorem annular_remainder (hr : r < 1) (hR : 1 < R) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hE : AnalyticOnNhd ℂ E (ringRegion r R)) (hε : ∀ w ∈ rims r R, ‖E w‖ ≤ ε) :
    AnalyticOnNhd ℂ (dslope (dslope E u) v) (ringRegion r R) ∧
      ∀ w ∈ ringRegion r R, ‖dslope (dslope E u) v w‖ ≤ remainderConst r R * ε := by
  refine ⟨(hE.dslope u).dslope v, ?_⟩
  have h := annular_dslope hr hR hu hE hε
  simp only [remainderConst, sq, mul_assoc]
  exact annular_dslope hr hR hv (hE.dslope u)
    (fun w hw => h w (boundary_ring (hr.trans hR).le hw))

#print axioms annular_remainder
end Wigner.Strip.Chord
