module
public import OvalJointRamp

@[expose] public section

/-! Global moving-segment charts from normalized analytic chord data. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Metric MeasureTheory Wigner.Fock Wigner.Strip.Interior

theorem gluedChordFactor_periodic {C : ℝ → ℝ → ℂ} {T : ℝ}
    (hT : Function.Periodic C T) (p : ℂ × ℂ) :
    gluedChordFactor C (p.1+(T:ℂ),p.2) = gluedChordFactor C p := by
  by_cases hp : p ∈ normalizedPatchUnion C
  · exact (gluedChordFactor_periodic_on hT hp).2
  have hq : (p.1+(T:ℂ),p.2) ∉ normalizedPatchUnion C := by
    intro h
    have hh := (gluedChordFactor_periodic_on hT.neg h).1
    exact hp (by simpa only [Complex.ofReal_neg,add_neg_cancel_right] using hh)
  classical
  have H (z : ℂ × ℂ) (hz : z ∉ normalizedPatchUnion C) : gluedChordFactor C z = 0 := by
    unfold gluedChordFactor
    rw [dite_eq_right]
    exact fun ⟨i,hi⟩ => hz (mem_iUnion.mpr ⟨i,hi⟩)
  rw [H _ hp,H _ hq]

def physicalChartFactor (C : ℝ → ℝ → ℂ) (l u : ℝ → ℝ) (t : ℝ) (z : ℂ) : ℂ :=
  gluedChordFactor C ((t:ℂ),normalizeProjection (l t) (u t) z)

/-- Derive both kinds of chart with their original-coordinate conventions. -/
theorem normalizedPatches_to_segmentCharts {K : Set ℂ} {l u : ℝ → ℝ} {C : ℝ → ℝ → ℂ}
    {R w : ℝ} (hw : 0 < w)
    (hwu : ∀ t, w ≤ projectionHalfWidth (l t) (u t))
    (hR : ∀ t, projectionHalfWidth (l t) (u t) ≤ R)
    (hproj : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hl : Function.Periodic l (2*π)) (hu : Function.Periodic u (2*π))
    (hper : Function.Periodic C (2*π))
    (hcover : ∀ t : ℝ, ∀ q ∈ Icc (-1:ℝ) 1,
      ((t:ℂ),(q:ℂ)) ∈ normalizedPatchUnion C ∧
      (gluedChordFactor C ((t:ℂ),(q:ℂ))).im = 0 ∧
      0 < (gluedChordFactor C ((t:ℂ),(q:ℂ))).re)
    (hch : ∀ t : ℝ, chordSlice K t =ᵐ[volume] (Ioc (l t) (u t)).indicator (fun y =>
      2 * (↑(Real.sqrt ((y-l t)*(u t-y))) : ℂ) * physicalChartFactor C l u t y))
    (hsupport : ∀ t : ℝ, ∃ a b : ℂ → ℂ, AnalyticAt ℂ a t ∧ AnalyticAt ℂ b t ∧
      ∀ᶠ v : ℝ in 𝓝 t, a v = (l v:ℂ) ∧ b v = (u v:ℂ)) :
    ∃ δ ε : ℝ, 0 < δ ∧
      (∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (physicalChartFactor C l u t)) ∧
      SegmentJointCharts K δ l u (physicalChartFactor C l u) ∧
      Function.Periodic (physicalChartFactor C l u) (2*π) ∧
      ∀ t y : ℝ, y ∈ Icc (l t) (u t) → 0 < (physicalChartFactor C l u t y).re := by
  obtain ⟨s,ε,hs,hε,hsub,hbound⟩ := gluedChordFactor_uniformTube (by positivity) hper
    (fun t _ q hq => (hcover t q hq).1)
  let δ := s*w/8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hord (t : ℝ) : l t < u t := by
    have hh := hw.trans_le (hwu t)
    unfold projectionHalfWidth at hh
    linarith
  have h₆ (t : ℝ) : 6*δ / projectionHalfWidth (l t) (u t) ≤ s := by
    apply (div_le_iff₀ (hw.trans_le (hwu t))).mpr
    have hm := mul_le_mul_of_nonneg_left (hwu t) hs.le
    dsimp [δ]
    nlinarith [mul_pos hs hw]
  have h₂ : 2*δ/w < s := by
    apply (div_lt_iff₀ hw).mpr
    dsimp [δ]
    nlinarith [mul_pos hs hw]
  have hAnalytic := (gluedChordFactor_analytic C).mono hsub
  have hpos (t y : ℝ) (hy : y ∈ Icc (l t) (u t)) :
      (physicalChartFactor C l u t y).im = 0 ∧ 0 < (physicalChartFactor C l u t y).re := by
    obtain ⟨q,hq,hEq⟩ := normalizeProjection_real (hord t) hy
    unfold physicalChartFactor
    rw [← hEq]
    exact (hcover t q hq).2
  refine ⟨δ,ε,hδ,?_,normalized_to_segmentJointCharts hs hw hδ h₂ hwu hproj
    hAnalytic hsupport,?_,fun t y hy => (hpos t y hy).2⟩
  · intro t
    let F : ℂ → ℂ := fun z => gluedChordFactor C ((t:ℂ),z)
    have hmem (z : ℂ) (hz : z ∈ thickening s (realSegment (-1) 1)) :
        ((t:ℂ),z) ∈ normalizedAngleTube s := ⟨by simpa using hs,hz⟩
    have ha : AnalyticOnNhd ℂ F (thickening s (realSegment (-1) 1)) :=
      fun z hz => (hAnalytic _ (hmem z hz)).fun_comp (f := fun v => ((t:ℂ),v))
        (analyticAt_const.prod analyticAt_id)
    exact ⟨_,_,normalized_to_segmentRampChart (hord t) (hR t) hδ (h₆ t) hε ha
      (fun z hz => hbound _ (hmem z hz)) (fun y hy => (hpos t y (Ioo_subset_Icc_self hy)).1) (hch t)⟩
  · intro t
    funext z
    simpa only [physicalChartFactor,hl t,hu t,Complex.ofReal_add] using
      gluedChordFactor_periodic hper ((t:ℂ),normalizeProjection (l t) (u t) z)

#print axioms normalizedPatches_to_segmentCharts
end Wigner.Oval
