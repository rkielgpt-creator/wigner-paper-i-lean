module
public import PlaneChart
public import Mathlib.Analysis.Convex.Strict

@[expose] public section

/-!
Exact support intervals and interior sections in physical coordinates.
Compactness and one inscribed ball give the two uniform width bounds.
Strict convexity supplies an interior point at every strictly intermediate
level, so both extrema of that compact line section are frontier points.
-/

noncomputable section
namespace Wigner.Oval
open Real Set Filter Topology Wigner.Fock

variable {K : Set ℂ} {t x l u : ℝ}

def projectionLower (K : Set ℂ) (t : ℝ) := sInf (lineProjection t '' K)
def projectionUpper (K : Set ℂ) (t : ℝ) := sSup (lineProjection t '' K)

theorem projection_interval (hk : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) (t : ℝ) :
    lineProjection t '' K = Icc (projectionLower K t) (projectionUpper K t) := by
  have hp : Continuous (lineProjection t) := by unfold lineProjection; fun_prop
  exact eq_Icc_of_connected_compact ((hc.isConnected hne).image _ hp.continuousOn) (hk.image hp)

theorem projection_regular (hk : IsCompact K) :
    Continuous (projectionLower K) ∧ Continuous (projectionUpper K) ∧
      Function.Periodic (projectionLower K) (2*π) ∧ Function.Periodic (projectionUpper K) (2*π) := by
  have hp : Continuous (Function.uncurry lineProjection) := by
    unfold Function.uncurry lineProjection
    fun_prop
  have he (t : ℝ) : lineProjection (t + 2*π) = lineProjection t := by
    funext z
    simp [lineProjection]
  exact ⟨hk.continuous_sInf hp, hk.continuous_sSup hp,
    fun t => by rw [projectionLower, projectionLower, he],
    fun t => by rw [projectionUpper, projectionUpper, he]⟩

private theorem ray_norm_projection (t q p : ℝ) :
    |q| ≤ ‖ray t q p‖ ∧ |p| ≤ ‖ray t q p‖ := by
  simpa [ray,coordinate] using
    And.intro (Complex.abs_re_le_norm (coordinate q p)) (Complex.abs_im_le_norm (coordinate q p))

theorem projection_widths (hk : IsCompact K) (hint : (interior K).Nonempty) :
    ∃ D R : ℝ, 0 < D ∧ 0 < R ∧ ∀ t,
      D ≤ projectionUpper K t - projectionLower K t ∧
      (projectionUpper K t - projectionLower K t) / 2 ≤ R := by
  obtain ⟨z,hz⟩ := hint
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨A,hA⟩ := hk.isBounded.exists_norm_le
  have ha := (norm_nonneg _).trans (hA _ (interior_subset hz))
  refine ⟨r, A + 1, hr, by positivity, ?_⟩
  intro t
  let I := lineProjection t '' K
  have hi : IsCompact I := hk.image (by unfold lineProjection; fun_prop)
  have hn : I.Nonempty := ⟨_,mem_image_of_mem _ (interior_subset hz)⟩
  have hline (q : ℝ) (hq : |q| < r) : lineProjection t z + q ∈ I := by
    refine ⟨z + ray t q 0,hball ?_,?_⟩
    · simpa [Metric.mem_ball, ray, coordinate] using hq
    · conv_rhs => rw [← lineProjection_ray t q 0]
      simp only [lineProjection, Complex.add_re, Complex.add_im]
      ring
  have hb (q : ℝ) (hq : q ∈ I) : |q| ≤ A := by
    obtain ⟨w,hw,rfl⟩ := hq
    obtain ⟨⟨a,b⟩,rfl⟩ := (planeChart t).surjective w
    rw [planeChart_apply] at hw ⊢
    rw [lineProjection_ray]
    exact (ray_norm_projection t a b).1.trans (hA _ hw)
  change r ≤ sSup I - sInf I ∧ (sSup I - sInf I) / 2 ≤ A + 1
  constructor
  · have hs : |r/2| < r := by rw [abs_of_pos (by positivity)]; linarith
    have hl := csInf_le hi.bddBelow (hline (-(r/2)) (by rwa [abs_neg]))
    have hu := le_csSup hi.bddAbove (hline (r/2) hs)
    linarith
  · linarith [(abs_le.mp (hb _ (hi.sInf_mem hn))).1,
      (abs_le.mp (hb _ (hi.sSup_mem hn))).2]

/-- A strictly intermediate coordinate is attained by an interior point. -/
theorem exists_interior_section (hs : StrictConvex ℝ K)
    (hp : lineProjection t '' K = Icc l u) (hx : x ∈ Ioo l u) :
    ∃ y, ray t x y ∈ interior K := by
  have hlt := hx.1.trans hx.2
  obtain ⟨z,hz,hzl⟩ := hp.symm.subset (left_mem_Icc.mpr hlt.le)
  obtain ⟨w,hw,hwu⟩ := hp.symm.subset (right_mem_Icc.mpr hlt.le)
  have hne : z ≠ w := by rintro rfl; exact hlt.ne (hzl.symm.trans hwu)
  obtain ⟨a,b,ha,hb,he,rfl⟩ := Ioo_subset_openSegment hx
  have hmem := hs hz hw hne ha hb he
  have hpr : lineProjection t (a • z + b • w) = a • l + b • u := by
    rw [← hzl, ← hwu]
    simp only [lineProjection, Complex.add_re, Complex.add_im, Complex.smul_re,
      Complex.smul_im,smul_eq_mul]
    ring
  obtain ⟨⟨q,p⟩,hq⟩ := (planeChart t).surjective (a • z + b • w)
  rw [← hq, planeChart_apply] at hmem hpr
  rw [lineProjection_ray] at hpr
  exact ⟨p, hpr ▸ hmem⟩

theorem exists_frontier_pair (hk : IsCompact K) (hs : StrictConvex ℝ K)
    (hp : lineProjection t '' K = Icc l u) (hx : x ∈ Ioo l u) :
    ∃ a b, a < b ∧ ray t x a ∈ frontier K ∧ ray t x b ∈ frontier K := by
  obtain ⟨v,hv⟩ := exists_interior_section hs hp hx
  let S := (ray t x) ⁻¹' K
  have hn : S.Nonempty := ⟨v, show ray t x v ∈ K from interior_subset hv⟩
  have hc : Continuous (ray t x) := by unfold ray coordinate; fun_prop
  have hS : IsCompact S := by
    obtain ⟨A,hA⟩ := hk.isBounded.exists_norm_le
    apply IsCompact.of_isClosed_subset (isCompact_Icc (a := -A) (b := A))
      (hk.isClosed.preimage hc)
    intro y hy
    exact abs_le.mp ((ray_norm_projection t x y).2.trans (hA _ hy))
  have hlt (y : ℝ) (hy : ray t x y ∈ interior K) : y ∈ Ioo (sInf S) (sSup S) := by
    have h : ∀ᶠ z in 𝓝 y, z ∈ S := hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hy)
    obtain ⟨a,ha,hay⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Iio y))).and
      eventually_mem_nhdsWithin).exists
    obtain ⟨b,hb,hyb⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi y))).and
      eventually_mem_nhdsWithin).exists
    exact ⟨(csInf_le hS.bddBelow ha).trans_lt hay, lt_of_lt_of_le hyb (le_csSup hS.bddAbove hb)⟩
  exact ⟨sInf S,sSup S,(hlt v hv).1.trans (hlt v hv).2,
    ⟨subset_closure (hS.sInf_mem hn),fun h => (hlt _ h).1.false⟩,
    ⟨subset_closure (hS.sSup_mem hn),fun h => (hlt _ h).2.false⟩⟩

#print axioms projection_interval
#print axioms projection_regular
#print axioms projection_widths
#print axioms exists_interior_section
#print axioms exists_frontier_pair

theorem projection_endpoints (hp : lineProjection t '' K = Icc l u) (h : l ≤ u) :
    projectionLower K t = l ∧ projectionUpper K t = u := by
  rw [projectionLower,projectionUpper,hp,csInf_Icc h,csSup_Icc h]
  exact ⟨rfl,rfl⟩

theorem projection_interior (hp : lineProjection t '' K = Icc l u)
    {z : ℂ} (hz : z ∈ interior K) : lineProjection t z ∈ Ioo l u := by
  obtain ⟨⟨q,p⟩,rfl⟩ := (planeChart t).surjective z
  rw [planeChart_apply] at hz ⊢
  rw [lineProjection_ray]
  have h : ∀ᶠ a in 𝓝 q, a ∈ Icc l u := by
    have hcont : Continuous (fun a => ray t a p) := by unfold ray coordinate; fun_prop
    filter_upwards [hcont.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hz)] with a ha
    exact hp.subset ⟨ray t a p, ha, lineProjection_ray _ _ _⟩
  obtain ⟨a,ha,haq⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Iio q))).and
    eventually_mem_nhdsWithin).exists
  obtain ⟨b,hb,hqb⟩ := ((h.filter_mono (nhdsWithin_le_nhds (s := Ioi q))).and
    eventually_mem_nhdsWithin).exists
  exact ⟨ha.1.trans_lt haq, lt_of_lt_of_le hqb hb.2⟩

theorem exists_projection_contacts (hp : lineProjection t '' K = Icc l u) (h : l ≤ u) :
    ∃ z ∈ frontier K, ∃ w ∈ frontier K, lineProjection t z = l ∧ lineProjection t w = u := by
  obtain ⟨z,hz,hzl⟩ := hp.symm.subset (left_mem_Icc.mpr h)
  obtain ⟨w,hw,hwu⟩ := hp.symm.subset (right_mem_Icc.mpr h)
  exact ⟨z, ⟨subset_closure hz, fun hi => (projection_interior hp hi).1.ne hzl.symm⟩,
    w, ⟨subset_closure hw, fun hi => (projection_interior hp hi).2.ne hwu⟩, hzl, hwu⟩

#print axioms projection_interior
#print axioms exists_projection_contacts
end Wigner.Oval
