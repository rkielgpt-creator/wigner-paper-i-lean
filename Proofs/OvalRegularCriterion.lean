module
public import OvalRegularCover
public import OvalPhysicalCharts
public import OvalDilationCriterion

@[expose] public section

/-! Exponential sufficiency for the actual localization of analytic ovals. -/
noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology MeasureTheory Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise

variable {K : Set ℂ}

/-- The physical chart premises follow from local analytically regular boundary arcs
with nonzero turning at every boundary point. -/
theorem regular_oval_segments (hk : IsCompact K) (hs : StrictConvex ℝ K)
    (hint : (interior K).Nonempty)
    (harc : ∀ z ∈ frontier K, ∃ (P : PlaneArc) (r : ℝ),
      P.RegularAt K r ∧ P.point r = z ∧ P.turningDet r ≠ 0) :
    ∃ R δ ε : ℝ, 0 < δ ∧
      let l := projectionLower K
      let u := projectionUpper K
      let G := physicalChartFactor (normalizedPhysicalFactor K l u) l u
      (∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t)) ∧
      (∀ t, lineProjection t '' K = Icc (l t) (u t)) ∧
      SegmentJointCharts K δ l u G ∧ Function.Periodic G (2*π) ∧
      ∀ t y : ℝ, y ∈ Icc (l t) (u t) → 0 < (G t y).re := by
  obtain ⟨D,R,hD,_,hbound⟩ := projection_widths hk hint
  obtain ⟨_,_,hl,hu⟩ := projection_regular hk
  have hp := projection_interval hk hs.convex (hint.mono interior_subset)
  have hcover (t : ℝ) := normalizedPhysicalCover_of_regular_frontier hk hs hint harc t
  have ho (t : ℝ) : projectionLower K t < projectionUpper K t := by
    linarith [(hbound t).1]
  obtain ⟨δ,ε,hδ,hc,hj,hper,hf⟩ := normalizedPatches_to_segmentCharts
    (w := D/2) (R := R) (by positivity)
    (fun t => by unfold projectionHalfWidth; linarith [(hbound t).1])
    (fun t => (hbound t).2) hp hl hu
    (normalizedPhysicalFactor_periodic K hl hu) (fun t => (hcover t).2)
    (fun t => normalizedPhysicalChord_ae (ho t) (hp t) (fun q hq => ((hcover t).2 q hq).1))
    (fun t => (hcover t).1)
  exact ⟨R,δ,ε,hδ,hc,hp,hj,hper,hf⟩

/-- Positive curvature sufficiency, with the actual unit-scale localization on T • K. -/
theorem regular_oval_dilates (hk : IsCompact K) (hs : StrictConvex ℝ K)
    (hint : (interior K).Nonempty)
    (harc : ∀ z ∈ frontier K, ∃ (P : PlaneArc) (r : ℝ),
      P.RegularAt K r ∧ P.point r = z ∧ P.turningDet r ≠ 0) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ T : ℝ in atTop,
      (∀ f : WaveSpace, (∫ z in T • K, wignerLp 1 f f z).re ≤
        (1 + A * exp (-c*T^2)) * ‖f‖^2) ∧
      (∀ z ∈ spectrum ℂ (localization (h := 1) zero_lt_one (hk.smul T)),
        z.im = 0 ∧ z.re ≤ 1 + A * exp (-c*T^2)) ∧
      localizationExcess (h := 1) zero_lt_one (hk.smul T) ≤ A * exp (-c*T^2) := by
  obtain ⟨R,δ,ε,hδ,hc,hp,hj,hper,hf⟩ := regular_oval_segments hk hs hint harc
  exact oval_segment_dilates hk hs.convex hint hc hp hper hδ hj hf

/-- The same excess estimate on each positive affine progression of squared radii. -/
theorem regular_oval_dilates_progression (hk : IsCompact K) (hs : StrictConvex ℝ K)
    (hint : (interior K).Nonempty)
    (harc : ∀ z ∈ frontier K, ∃ (P : PlaneArc) (r : ℝ),
      P.RegularAt K r ∧ P.point r = z ∧ P.turningDet r ≠ 0)
    {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ B d : ℝ, 0 < B ∧ 0 < d ∧ ∀ᶠ n : ℕ in atTop, 0 < a*n+b ∧
      localizationExcess (h := 1) zero_lt_one (hk.smul (√(a*n+b))) ≤ B * exp (-d*n) := by
  obtain ⟨A,c,hA,hc,he⟩ := regular_oval_dilates hk hs hint harc
  exact localizationExcess_progression hk hA hc (he.mono fun _ h => h.2.2) ha b

#print axioms regular_oval_segments
#print axioms regular_oval_dilates
#print axioms regular_oval_dilates_progression
end Wigner.Oval
