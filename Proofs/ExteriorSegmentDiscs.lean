module
public import ExteriorRadonSegment
public import ExteriorLipschitz

@[expose] public section

/-! Complex-disc bounds for the actual continued filter. The midpoint drops
out of the Cauchy estimate, so only the upper half-width is needed. -/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Metric Wigner.Strip.Interior

variable {K V W : Set ℂ} {R δ ε a b t r : ℝ} {g : ℂ → ℂ}
    {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}

def segmentInteriorBound (R δ ε : ℝ) : ℝ :=
  ((δ + (R + 2*δ)) * ε + R^2 / π * (ε / δ * 2)) / δ

namespace SegmentRampChart
variable (h : SegmentRampChart R δ ε V W K t a b g)
include h

theorem interiorBound_nonneg : 0 ≤ segmentInteriorBound R δ ε := by
  have hδ := h.width
  have hR := h.radius
  have hε := h.error
  unfold segmentInteriorBound
  positivity

/-- Any point within twice the chart scale of the projected segment
has a full Cauchy disc and the uniform continuation estimate there. -/
theorem interior_disc {y : ℝ} (hy : y ∈ Icc a b) {z : ℂ}
    (hz : dist z (y : ℂ) ≤ 2*δ) :
    closedBall z δ ⊆ V ∧ ‖interiorF g a b z‖ ≤ segmentInteriorBound R δ ε := by
  have hδ := h.width
  have hR := h.radius
  have hε := h.error
  have hb : closedBall z δ ⊆ V := by
    apply Subset.trans _ (h.inner y hy)
    apply closedBall_subset_closedBall'
    linarith
  refine ⟨hb, ?_⟩
  have ha := h.mem_segment (left_mem_Icc.mpr h.order.le)
  have hb' := h.mem_segment (right_mem_Icc.mpr h.order.le)
  have hm : ‖z - ((a:ℂ) + b)/2‖ ≤ R + 2*δ := by
    have hy' : ‖(y:ℂ) - ((a:ℂ) + b)/2‖ ≤ R := by
      rw [show (y:ℂ) - ((a:ℂ) + b)/2 = ↑(y - (a+b)/2) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [hy.1,h.halfWidth], by linarith [hy.2,h.halfWidth]⟩
    rw [dist_eq_norm] at hz
    exact (norm_sub_le_norm_sub_add_norm_sub z (y:ℂ) _).trans (by linarith)
  have hc : ‖(((b:ℂ) - a)/2)^2 / (π : ℂ)‖ ≤ R^2 / π := by
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg pi_pos.le,
      show ((b:ℂ) - a)/2 = ↑((b-a)/2) by push_cast; rfl,
      Complex.norm_of_nonneg (half_pos (sub_pos.mpr h.order)).le]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (half_pos (sub_pos.mpr h.order)).le h.halfWidth 2) pi_pos.le
  apply (interiorF_bound h.convex h.opened ha hb' h.analytic h.close hδ h.outer hb).trans
  unfold segmentInteriorBound
  gcongr

theorem expanded_disc (hr : r ≤ δ) {s : ℝ} (hs : s ∈ Icc (a-r) (b+r)) :
    closedBall (s:ℂ) δ ⊆ V ∧
    ∀ z ∈ closedBall (s:ℂ) δ, ‖interiorF g a b z‖ ≤ segmentInteriorBound R δ ε := by
  let y := projIcc a b h.order.le s
  have hy : (y : ℝ) = max a (min b s) := coe_projIcc a b h.order.le s
  have hsy : dist (s:ℂ) ↑(y:ℝ) ≤ δ := by
    rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, hy, abs_le]
    constructor
    · have hle : max a (min b s) ≤ s + δ :=
        max_le (by linarith [hs.1]) ((min_le_right _ _).trans (by linarith [h.width]))
      linarith
    · have hle : s - δ ≤ max a (min b s) :=
        le_trans (le_min (by linarith [hs.2]) (by linarith [h.width])) (le_max_right _ _)
      linarith
  have hbound (z : ℂ) (hz : z ∈ closedBall (s:ℂ) δ) :=
    h.interior_disc (z := z) y.property
      ((dist_triangle z (s:ℂ) ↑(y:ℝ)).trans
        (by linarith [mem_closedBall.mp hz]))
  exact ⟨fun z hz => (hbound z hz).1 (mem_closedBall_self h.width.le),
    fun z hz => (hbound z hz).2⟩

theorem interior_bound_of_dist (hp : lineProjection t '' K = Icc a b)
    {x : ℝ} (hx : Metric.infDist x (lineProjection t '' K) ≤ δ) :
    ‖interiorF g a b x‖ ≤ segmentInteriorBound R δ ε := by
  rw [hp] at hx
  obtain ⟨y,hy,he⟩ := isCompact_Icc.exists_infDist_eq_dist (nonempty_Icc.mpr h.order.le) x
  apply (h.interior_disc hy (z := x) ?_).2
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, ← he]
  linarith [h.width]

#print axioms interior_disc
#print axioms expanded_disc
#print axioms interior_bound_of_dist
end SegmentRampChart


/-- The chart itself supplies every complex-disc hypothesis of the scale
comparison, even when the midpoint moves. -/
theorem ovalTrimSymbol_scale_of_segmentRampCharts {χ ψ : ℝ → ℝ} {η : ℝ}
    (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hη : 0 < η) (hr : 0 ≤ r) (hrδ : r ≤ δ)
    (hχ : ∀ v, χ v ∈ Icc (0:ℝ) 1) (hcut : ∀ v, r ≤ v → χ v = 0) (hcχ : ContDiff ℝ 1 χ)
    (hψ : ∀ v, ψ v ∈ Icc (0:ℝ) 1) (hz : ∀ v, v ≤ 1 → ψ v = 0)
    (hone : ∀ v, 2 ≤ v → ψ v = 1) (hcψ : ContDiff ℝ 1 ψ) :
    ∃ d B : ℝ, 0 < d ∧ 2*d ≤ η ∧ 0 ≤ B ∧ B*d ≤ 1/4 ∧
      (∀ t x y : ℝ, ovalLineDist K (t,y) ≤ ovalLineDist K (t,x) + |x-y|) ∧
      (∀ t x y : ℝ, ovalTrimSymbol K l u G χ ψ η (t,y) ≤
        ovalTrimSymbol K l u G χ ψ η (t,x) + B * |x-y|) := by
  obtain ⟨_,_,h₀⟩ := hc 0
  have hw (t : ℝ) : l t < u t := by
    obtain ⟨_,_,h⟩ := hc t
    exact h.order
  apply ovalTrimSymbol_scale_of_discs hk hp hw hη hr h₀.interiorBound_nonneg h₀.width
    hχ hcut hcχ hψ hz hone hcψ
  · intro t
    obtain ⟨V,_,h⟩ := hc t
    exact ⟨V,h.convex,h.opened,h.analytic.mono h.sub,
      h.mem_segment (left_mem_Icc.mpr h.order.le),
      h.mem_segment (right_mem_Icc.mpr h.order.le),
      fun _ hs => (h.expanded_disc hrδ hs).1⟩
  · intro t s hs
    obtain ⟨_,_,h⟩ := hc t
    exact (h.expanded_disc hrδ hs).2

#print axioms ovalTrimSymbol_scale_of_segmentRampCharts
end Wigner.Fock
