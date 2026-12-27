module
public import OvalPeriodicTube

@[expose] public section

/-! Local joint charts from a fixed normalized tube and analytic support endpoints. -/
noncomputable section
namespace Wigner.Oval
open Set Filter Topology Metric MeasureTheory Wigner.Fock Wigner.Strip.Interior

def complexNormalizeProjection (a b z : ℂ) : ℂ :=
  (z-(a+b)/2)/((b-a)/2)

theorem complexNormalizeProjection_real_endpoints (a b : ℝ) (z : ℂ) :
    complexNormalizeProjection a b z = normalizeProjection a b z := by
  unfold complexNormalizeProjection normalizeProjection projectionHalfWidth
  push_cast
  rfl

theorem normalizedProjection_maps_cthickening {a b w s r : ℝ}
    (hab : a < b) (hw : 0 < w) (hw' : w ≤ projectionHalfWidth a b) (hr : 0 ≤ r) (hsmall : r/w < s) :
    MapsTo (normalizeProjection a b) (cthickening r (realSegment a b))
      (thickening s (realSegment (-1) 1)) := by
  intro z hz
  have hk : IsCompact (realSegment a b) := isCompact_Icc.image Complex.continuous_ofReal
  rw [hk.cthickening_eq_biUnion_closedBall hr] at hz
  obtain ⟨p,hpz⟩ := mem_iUnion.mp hz
  obtain ⟨hp,hpz⟩ := mem_iUnion.mp hpz
  obtain ⟨q,hq,rfl⟩ := hp
  refine mem_thickening_iff.mpr ⟨_,normalizeProjection_real hab hq,?_⟩
  rw [normalizeProjection_dist hab]
  have hd := hw.trans_le hw'
  exact ((div_le_div_iff_of_pos_right hd).mpr (mem_closedBall.mp hpz)).trans_lt
    ((div_le_div_of_nonneg_left hr hw hw').trans_lt hsmall)

set_option maxHeartbeats 600000 in
/-- Shrink the angle domain while retaining a fixed collar in position. -/
theorem normalized_to_segmentJointCharts {K : Set ℂ} {l u : ℝ → ℝ}
    {F : ℂ × ℂ → ℂ} {s w r : ℝ} (hs : 0 < s) (hw : 0 < w) (hr : 0 < r)
    (hsmall : (2*r)/w < s) (hwu : ∀ t, w ≤ projectionHalfWidth (l t) (u t))
    (hproj : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hF : AnalyticOnNhd ℂ F (normalizedAngleTube s))
    (hsupport : ∀ t : ℝ, ∃ a b : ℂ → ℂ, AnalyticAt ℂ a t ∧ AnalyticAt ℂ b t ∧
      ∀ᶠ v : ℝ in 𝓝 t, a v = (l v:ℂ) ∧ b v = (u v:ℂ)) :
    SegmentJointCharts K r l u
      (fun t z => F ((t:ℂ),normalizeProjection (l t) (u t) z)) := by
  intro t
  obtain ⟨a,b,ha,hb,he⟩ := hsupport t
  have hl : a t = (l t:ℂ) := he.self_of_nhds.1
  have hu : b t = (u t:ℂ) := he.self_of_nhds.2
  have hlt : l t < u t := by
    have := hw.trans_le (hwu t)
    unfold projectionHalfWidth at this
    linarith
  let S := realSegment (l t) (u t)
  let V := thickening (2*r) S
  let D := cthickening (2*r) S
  let N : ℂ × ℂ → ℂ × ℂ := fun p =>
    (p.1,complexNormalizeProjection (a p.1) (b p.1) p.2)
  have hO : IsOpen (normalizedAngleTube s) :=
    (isOpen_lt Complex.continuous_im.abs continuous_const).prod isOpen_thickening
  have hV : IsOpen V := isOpen_thickening
  have hS : IsCompact S := isCompact_Icc.image Complex.continuous_ofReal
  have hD : IsCompact D := hS.cthickening
  have hVC : Convex ℝ V := by
    apply Convex.thickening
    change Convex ℝ ((Complex.ofRealCLM : ℝ → ℂ) '' Icc (l t) (u t))
    exact (convex_Icc _ _).linear_image Complex.ofRealCLM.toLinearMap
  have hra : a t ∈ V := by
    rw [hl]
    exact self_subset_thickening (by positivity) _ (mem_image_of_mem _ ⟨le_rfl,hlt.le⟩)
  have hrb : b t ∈ V := by
    rw [hu]
    exact self_subset_thickening (by positivity) _ (mem_image_of_mem _ ⟨hlt.le,le_rfl⟩)
  have hne : (b t-a t)/2 ≠ 0 := by
    rw [hl,hu,div_ne_zero_iff,← Complex.ofReal_sub]
    exact ⟨by exact_mod_cast (sub_pos.mpr hlt).ne',by norm_num⟩
  have hLocal : ∀ z ∈ D, ∀ᶠ p : ℂ × ℂ in 𝓝 ((t:ℂ),z), N p ∈ normalizedAngleTube s := by
    intro z hz
    have hc : ContinuousAt N ((t:ℂ),z) := by
      unfold N complexNormalizeProjection
      have hcf : ContinuousAt (Prod.fst : ℂ × ℂ → ℂ) ((t:ℂ),z) := continuousAt_fst
      have hca : ContinuousAt (fun p : ℂ × ℂ => a p.1) ((t:ℂ),z) :=
        ha.continuousAt.comp_of_eq hcf rfl
      have hcb : ContinuousAt (fun p : ℂ × ℂ => b p.1) ((t:ℂ),z) :=
        hb.continuousAt.comp_of_eq hcf rfl
      exact hcf.prodMk ((continuousAt_snd.sub ((hca.add hcb).div_const 2)).div
        ((hcb.sub hca).div_const 2) hne)
    apply hc.preimage_mem_nhds
    apply hO.mem_nhds
    change |(t:ℂ).im| < s ∧ complexNormalizeProjection (a t) (b t) z ∈ _
    refine ⟨by simpa using hs,?_⟩
    rw [hl,hu,complexNormalizeProjection_real_endpoints]
    exact normalizedProjection_maps_cthickening hlt hw (hwu t) (by positivity) hsmall hz
  have hN := hD.eventually_forall_of_forall_eventually (x₀ := (t:ℂ)) (P := fun v z => N (v,z) ∈ normalizedAngleTube s) hLocal
  have hEv : ∀ᶠ v : ℂ in 𝓝 (t:ℂ), (∀ z ∈ D, N (v,z) ∈ normalizedAngleTube s) ∧
      AnalyticAt ℂ a v ∧ AnalyticAt ℂ b v ∧ (b v-a v)/2 ≠ 0 ∧ a v ∈ V ∧ b v ∈ V := by
    have hNZ := (((hb.continuousAt.sub ha.continuousAt).div_const 2).preimage_mem_nhds
      (isOpen_ne.mem_nhds hne))
    filter_upwards [hN,ha.eventually_analyticAt,hb.eventually_analyticAt,hNZ,
      ha.continuousAt.preimage_mem_nhds (hV.mem_nhds hra),
      hb.continuousAt.preimage_mem_nhds (hV.mem_nhds hrb)] with v h₁ h₂ h₃ h₄ h₅ h₆
    exact ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩
  obtain ⟨U,hU,hUo,hUt⟩ := _root_.mem_nhds_iff.mp hEv
  let g : ℂ → ℂ → ℂ := fun v z => F (N (v,z))
  refine ⟨U,V,g,a,b,hUo,hV,hVC,?_,fun v hv => (hU hv).2.1,
    fun v hv => (hU hv).2.2.1,fun v hv => (hU hv).2.2.2.2.1,
    fun v hv => (hU hv).2.2.2.2.2,hUt,?_,?_⟩
  · intro p hp
    have hq := hU hp.1
    have hd : p.2 ∈ D := thickening_subset_cthickening _ _ hp.2
    have hA := (hq.2.1).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p)
    have hB := (hq.2.2.1).comp ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p)
    exact (hF (N p) (hq.1 p.2 hd)).fun_comp
      ((ContinuousLinearMap.fst ℂ ℂ ℂ).analyticAt p |>.prod
        ((((ContinuousLinearMap.snd ℂ ℂ ℂ).analyticAt p).sub ((hA.add hB).div_const (c := (2:ℂ)))).div
          ((hB.sub hA).div_const (c := (2:ℂ))) hq.2.2.2.1))
  · intro z hz p hp
    have hproj' : lineProjection t z ∈ Icc (l t) (u t) :=
      (hproj t).subset (mem_image_of_mem _ hz)
    exact mem_thickening_iff.mpr ⟨_,mem_image_of_mem _ hproj',
      (mem_closedBall.mp hp).trans_lt (by linarith)⟩
  · filter_upwards [he] with v hv
    refine ⟨fun z _ => ?_,hv.1,hv.2⟩
    change F ((v:ℂ),complexNormalizeProjection (a v) (b v) z) = _
    rw [hv.1,hv.2,complexNormalizeProjection_real_endpoints]

#print axioms normalized_to_segmentJointCharts
end Wigner.Oval
