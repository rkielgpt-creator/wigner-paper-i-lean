module
public import OvalChartGluing

@[expose] public section

/-! Transfer a normalized chord tube to the moving-segment ramp convention. -/
noncomputable section
namespace Wigner.Oval
open Set Filter Topology Metric MeasureTheory Wigner.Fock Wigner.Strip.Interior

def realSegment (a b : ℝ) : Set ℂ := ((↑) : ℝ → ℂ) '' Icc a b

def projectionHalfWidth (a b : ℝ) : ℝ := (b-a)/2

def normalizeProjection (a b : ℝ) (z : ℂ) : ℂ :=
  (z-((a+b)/2:ℝ)) / (projectionHalfWidth a b : ℂ)

theorem normalizeProjection_real {a b y : ℝ} (hab : a < b) (hy : y ∈ Icc a b) :
    normalizeProjection a b y ∈ realSegment (-1) 1 := by
  have hw : 0 < projectionHalfWidth a b := by unfold projectionHalfWidth; linarith
  refine ⟨(y-(a+b)/2)/projectionHalfWidth a b, ?_, ?_⟩
  · constructor
    · apply (le_div_iff₀ hw).mpr
      unfold projectionHalfWidth
      linarith [hy.1]
    · apply (div_le_iff₀ hw).mpr
      unfold projectionHalfWidth
      linarith [hy.2]
  · unfold normalizeProjection
    push_cast
    rfl

theorem normalizeProjection_dist {a b : ℝ} (hab : a < b) (z w : ℂ) :
    dist (normalizeProjection a b z) (normalizeProjection a b w) =
      dist z w / projectionHalfWidth a b := by
  have hw : 0 < projectionHalfWidth a b := by unfold projectionHalfWidth; linarith
  let d : ℂ := (projectionHalfWidth a b : ℂ)
  rw [dist_eq_norm,dist_eq_norm]
  have h : normalizeProjection a b z - normalizeProjection a b w = (z-w)/d := by
    unfold normalizeProjection
    rw [← sub_div]
    congr 1
    ring
  rw [h,norm_div]
  simp only [d,Complex.norm_real,Real.norm_of_nonneg hw.le]

/-- Transfer a normalized analytic tube on one line to the ramp chart. -/
theorem normalized_to_segmentRampChart {K : Set ℂ} {t a b R δ ε s : ℝ}
    {F : ℂ → ℂ} (hab : a < b) (hR : projectionHalfWidth a b ≤ R)
    (hδ : 0 < δ) (hs : 6*δ / projectionHalfWidth a b ≤ s) (hε : 0 ≤ ε)
    (ha : AnalyticOnNhd ℂ F (thickening s (realSegment (-1) 1)))
    (hF : ∀ z ∈ thickening s (realSegment (-1) 1), ‖F z-1‖≤ε)
    (hre : ∀ x ∈ Ioo a b, (F (normalizeProjection a b x)).im = 0)
    (hch : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun x =>
      2 * (↑(Real.sqrt ((x-a)*(b-x))) : ℂ) * F (normalizeProjection a b x))) :
    SegmentRampChart R δ ε (thickening (4*δ) (realSegment a b))
      (thickening (6*δ) (realSegment a b)) K t a b (F ∘ normalizeProjection a b) := by
  have hc : Convex ℝ (realSegment a b) := by
    change Convex ℝ ((Complex.ofRealCLM : ℝ → ℂ) '' Icc a b)
    exact (convex_Icc a b).linear_image Complex.ofRealCLM.toLinearMap
  have hw : 0 < projectionHalfWidth a b := by unfold projectionHalfWidth; linarith
  have hm : MapsTo (normalizeProjection a b) (thickening (6*δ) (realSegment a b))
      (thickening s (realSegment (-1) 1)) := by
    intro z hz
    obtain ⟨_,⟨y,hy,rfl⟩,hyz⟩ := mem_thickening_iff.mp hz
    apply mem_thickening_iff.mpr
    refine ⟨normalizeProjection a b y,normalizeProjection_real hab hy,?_⟩
    rw [normalizeProjection_dist hab]
    exact ((div_lt_div_iff_of_pos_right hw).mpr hyz).trans_le hs
  refine ⟨hδ,hε,hc.thickening _,isOpen_thickening,?_,?_,hab,hR,?_,?_,hre,hch⟩
  · intro y hy z hz
    exact mem_thickening_iff.mpr ⟨(y:ℂ),mem_image_of_mem _ hy,
      (mem_closedBall.mp hz).trans_lt (by linarith)⟩
  · intro z hz w hW
    obtain ⟨y,hy,hyz⟩ := mem_thickening_iff.mp hz
    apply mem_thickening_iff.mpr
    refine ⟨y,hy,(dist_triangle w z y).trans_lt ?_⟩
    have hd := mem_closedBall.mp hW
    linarith
  · apply ha.comp _ hm
    intro z _
    exact (analyticAt_id.sub analyticAt_const).div_const
  · intro z hz
    exact hF _ (hm hz)

#print axioms normalized_to_segmentRampChart
end Wigner.Oval
