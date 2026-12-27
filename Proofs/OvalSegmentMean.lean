module
public import ExteriorSegmentDiscs
public import OvalSegmentCollar
public import RealChart

@[expose] public section

/-! Angular analytic continuation on the actual moving projection segments.
The complexification uses two independent variables for the two real coordinates.
Neither the midpoint nor the angular chart is required to be global. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior
open scoped Interval ComplexConjugate
variable {K : Set ℂ} {R δ ε r ρ : ℝ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ} {χ : ℝ → ℝ}

/-- Complex points above moving projection segments. -/
def projectedTube (K : Set ℂ) (r : ℝ) : Set (ℝ × ℂ) :=
  {p | ∃ y ∈ K, dist p.2 (lineProjection p.1 y : ℂ) ≤ r}

/-- Local complex charts for the chord factor, as in the strip argument,
with spatial coverage only along the projection at the central direction. -/
def SegmentJointCharts (K : Set ℂ) (r : ℝ) (l u : ℝ → ℝ) (G : ℝ → ℂ → ℂ) : Prop :=
  ∀ t : ℝ, ∃ (U V : Set ℂ) (g : ℂ → ℂ → ℂ) (a b : ℂ → ℂ),
    IsOpen U ∧ IsOpen V ∧ Convex ℝ V ∧
    AnalyticOnNhd ℂ (Function.uncurry g) (U ×ˢ V) ∧
    AnalyticOnNhd ℂ a U ∧ AnalyticOnNhd ℂ b U ∧ MapsTo a U V ∧ MapsTo b U V ∧
    (t : ℂ) ∈ U ∧ (∀ y ∈ K, Metric.closedBall (lineProjection t y : ℂ) r ⊆ V) ∧
    ∀ᶠ s : ℝ in 𝓝 t, EqOn (g s) (G s) V ∧ a s = ↑(l s) ∧ b s = ↑(u s)

theorem SegmentJointCharts.continuousOn (charts : SegmentJointCharts K r l u G) :
    ContinuousOn (fun p : ℝ × ℂ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      (projectedTube K r) := by
  rintro p ⟨y,hy,hd⟩
  obtain ⟨U,V,g,a,b,hU,ho,hV,hg,ha,hb,ma,mb,ht,hx,he⟩ := charts p.1
  have hz : p.2 ∈ V := hx y hy (Metric.mem_closedBall.mpr hd)
  have hc : Continuous (fun p : ℝ × ℂ => ((p.1 : ℂ), p.2)) := by fun_prop
  have hf := (interiorF_joint hU ho hV hg ha hb ma mb
    ((p.1 : ℂ), p.2) ⟨ht,hz⟩).continuousAt
  apply ContinuousAt.continuousWithinAt
  apply (hf.comp (f := fun p : ℝ × ℂ => ((p.1 : ℂ), p.2)) hc.continuousAt).congr
  have ht' : ContinuousAt (fun q : ℝ × ℂ => (q.1 : ℂ)) p := by fun_prop
  filter_upwards [continuous_fst.continuousAt.tendsto.eventually he,
    ht'.preimage_mem_nhds (hU.mem_nhds ht),
    continuous_snd.continuousAt.preimage_mem_nhds (ho.mem_nhds hz)] with q hq hu hv
  simp only [Function.comp_apply, ← hq.2.1, ← hq.2.2]
  exact interiorF_congr_on ho hV (ma hu) (mb hu) hv hq.1

theorem SegmentJointCharts.continuousOn_real (charts : SegmentJointCharts K r l u G)
    (hk : IsCompact K) (hne : K.Nonempty) :
    ContinuousOn (fun p : ℝ × ℝ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      {p | ovalLineDist K p ≤ r} := by
  refine charts.continuousOn.comp (f := fun p : ℝ × ℝ => (p.1, (p.2 : ℂ)))
    (by fun_prop) ?_
  intro p hp
  have hc : Continuous (lineProjection p.1) := by unfold lineProjection; fun_prop
  obtain ⟨_,⟨y,hy,rfl⟩,he⟩ := (hk.image hc).exists_infDist_eq_dist (hne.image _) p.2
  refine ⟨y,hy,?_⟩
  change dist (p.2:ℂ) (lineProjection p.1 y : ℂ) ≤ r
  rw [dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, ← dist_eq_norm, ← he]
  exact hp

theorem dist_lineProjection_le (t : ℝ) (z y : ℂ) :
    dist (lineProjection t z) (lineProjection t y) ≤ dist z y := by
  have h (w : ℂ) : lineProjection t w = (conj (circleMap 0 1 t) * w).re := by
    simp [lineProjection, circleMap_zero, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  rw [Real.dist_eq, h, h, ← Complex.sub_re, ← mul_sub, dist_eq_norm]
  exact (Complex.abs_re_le_norm _).trans (by simp)

private def project (p : ℂ × ℂ) (t : ℝ) : ℂ := p.1 * cos t + p.2 * sin t
private def coords : ℂ →L[ℝ] ℂ × ℂ :=
  (Complex.ofRealCLM.comp Complex.reCLM).prod (Complex.ofRealCLM.comp Complex.imCLM)

private theorem project_coords (z : ℂ) (t : ℝ) :
    project (coords z) t = (lineProjection t z : ℂ) := by
  simp [project,coords,lineProjection]

private theorem project_continuous :
    Continuous (fun p : (ℂ × ℂ) × ℝ => (p.2,project p.1 p.2)) := by
  unfold project
  fun_prop

private theorem projected_tube_nhds {z : ℂ} (hz : z ∈ Metric.thickening r K) :
    ∃ U V : Set ℂ, IsOpen U ∧ IsOpen V ∧ coords z ∈ U ×ˢ V ∧
      ∀ p ∈ U ×ˢ V, ∀ t ∈ [[-π,π]], (t,project p t) ∈ projectedTube K r := by
  obtain ⟨y,hy,hzy⟩ := Metric.mem_thickening_iff.mp hz
  let D := {q : (ℂ × ℂ) × ℝ | dist (project q.1 q.2) (lineProjection q.2 y : ℂ) < r}
  have ho : IsOpen D := by
    apply isOpen_lt _ continuous_const
    unfold project lineProjection
    fun_prop
  have hsub : {coords z} ×ˢ [[-π,π]] ⊆ D := by
    rintro ⟨p,t⟩ ⟨hp,_⟩
    have he : p = coords z := hp
    change dist (project p t) (lineProjection t y : ℂ) < r
    rw [he,project_coords,dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,← dist_eq_norm]
    exact (dist_lineProjection_le t z y).trans_lt hzy
  obtain ⟨B,T,hB,_,hmem,hT,hBT⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_uIcc ho hsub
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp
    (hB.mem_nhds (hmem (mem_singleton (coords z))))
  obtain ⟨U',hU',hoU,hu⟩ := mem_nhds_iff.mp hU
  obtain ⟨V',hV',hoV,hv⟩ := mem_nhds_iff.mp hV
  refine ⟨U',V',hoU,hoV,⟨hu,hv⟩,?_⟩
  intro p hp t ht
  have hpt : (p,t) ∈ D := hBT ⟨hUV ⟨hU' hp.1,hV' hp.2⟩,hT ht⟩
  exact ⟨y,hy,le_of_lt hpt⟩

private def profile (l u : ℝ → ℝ) (G : ℝ → ℂ → ℂ) (p : ℂ × ℂ) (t : ℝ) : ℂ :=
  interiorF (G t) (l t) (u t) (project p t)

private theorem projected_integrable {z : ℂ} (hz : z ∈ Metric.thickening r K)
    (hcont : ContinuousOn (fun p : ℝ × ℂ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      (projectedTube K r)) :
    IntervalIntegrable (profile l u G (coords z)) volume (-π) π := by
  obtain ⟨U,V,_,_,hp,hs⟩ := projected_tube_nhds hz
  apply ContinuousOn.intervalIntegrable
  exact hcont.comp (f := fun t => (t,project (coords z) t))
    (by unfold project; fun_prop) (hs _ hp)

private theorem project_analytic (p : ℂ × ℂ) (t : ℝ) :
    AnalyticAt ℂ (fun q => project q t) p := by
  exact (analyticAt_fst.fun_mul (analyticAt_const (v := (cos t : ℂ)))).fun_add
    (analyticAt_snd.fun_mul (analyticAt_const (v := (sin t : ℂ))))

private theorem slice_analytic {V W : Set ℂ} {t : ℝ} {p : ℂ × ℂ}
    (h : SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hz : project p t ∈ V) :
    AnalyticAt ℂ (fun q => profile l u G q t) p := by
  have hH := halfHilbert_slice h.convex h.opened
    (h.mem_segment (left_mem_Icc.mpr h.order.le))
    (h.mem_segment (right_mem_Icc.mpr h.order.le)) (h.analytic.mono h.sub)
  have ha : AnalyticAt ℂ (interiorF (G t) (l t) (u t)) (project p t) :=
    analyticAt_const.fun_sub (hH _ hz).deriv
  exact ha.fun_comp (f := fun q => project q t) (project_analytic p t)

private theorem profile_cont_aux {H : ℝ × ℂ → ℂ} {U V : Set ℂ}
    (hcont : ContinuousOn H (projectedTube K r))
    (hs : ∀ p ∈ U ×ˢ V, ∀ t ∈ [[-π,π]], (t,project p t) ∈ projectedTube K r) :
    ContinuousOn (Function.uncurry (fun p t => H (t,project p t)))
      ((U ×ˢ V) ×ˢ [[-π,π]]) :=
  hcont.comp project_continuous.continuousOn (fun _ hq => hs _ hq.1 _ hq.2)

/-- Two-variable complex extension of the uncut angular integral at every
point of the collar. Only joint continuity on the moving tube is needed. -/
private theorem projected_analytic {z : ℂ} (hz : z ∈ Metric.thickening r K)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t)) (hr : r ≤ 2*δ)
    (hcont : ContinuousOn (fun p : ℝ × ℂ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      (projectedTube K r)) :
    AnalyticAt ℂ (fun p => ∫ t in (-π)..π, profile l u G p t) (coords z) := by
  obtain ⟨U,V,hU,hV,hm,hs⟩ := projected_tube_nhds hz
  refine joint_interval hU hV (F := profile l u G)
    (profile_cont_aux hcont hs) ?_ _ hm
  intro t ht p hm'
  have hd' : ∃ y ∈ K, dist (project p t) (lineProjection t y : ℂ) ≤ r := hs _ hm' _ ht
  obtain ⟨y,hy,hd⟩ := hd'
  obtain ⟨V',W,h⟩ := hc t
  have hy' : lineProjection t y ∈ Icc (l t) (u t) := (hp t).subset (mem_image_of_mem _ hy)
  have hz' : project p t ∈ V' :=
    (h.interior_disc (z := project p t) hy' (hd.trans hr)).1 (Metric.mem_closedBall_self h.width.le)
  exact slice_analytic (p := p) (l := l) (u := u) (G := G) h hz'

private theorem mean_eq_integral {z : ℂ} (hz : z ∈ Metric.thickening r K)
    (hcont : ContinuousOn (fun p : ℝ × ℂ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      (projectedTube K r)) (hχ : ∀ v, v ∈ Icc (0:ℝ) r → χ v = 1) :
    (meanRidge (ovalFamilyGamma K l u G χ) z).re =
      (∫ t in (-π)..π, profile l u G (coords z) t).re / (2*π) := by
  have hF := projected_integrable hz hcont
  obtain ⟨y,hy,hd⟩ := Metric.mem_thickening_iff.mp hz
  have he (t : ℝ) : ovalFamilyGamma K l u G χ (t,lineProjection t z) =
      Complex.reCLM (profile l u G (coords z) t) := by
    have hm : Metric.infDist (lineProjection t z) (lineProjection t '' K) ≤ r :=
      (Metric.infDist_le_dist_of_mem (mem_image_of_mem _ hy)).trans
        ((dist_lineProjection_le _ _ _).trans hd.le)
    simp only [ovalFamilyGamma, ovalGamma, hχ _ ⟨Metric.infDist_nonneg,hm⟩, one_mul,
      profile, project_coords, Complex.reCLM_apply]
  unfold meanRidge
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
    (by linarith [pi_pos] : -π ≤ π), intervalIntegral.integral_ofReal]
  simp_rw [he]
  rw [Complex.reCLM.intervalIntegral_comp_comm hF,
    show (2*(π:ℂ))⁻¹ = ↑((2*π:ℝ)⁻¹) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.ofReal_re, Complex.reCLM_apply]
  ring

theorem ovalGamma_segment_mean_analytic
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t)) (hr : r ≤ 2*δ)
    (hcont : ContinuousOn (fun p : ℝ × ℂ => interiorF (G p.1) (l p.1) (u p.1) p.2)
      (projectedTube K r)) (hχ : ∀ v, v ∈ Icc (0:ℝ) r → χ v = 1) :
    AnalyticOnNhd ℝ (fun z => (meanRidge (ovalFamilyGamma K l u G χ) z).re)
      (Metric.thickening r K) := by
  intro z hz
  have ha := (projected_analytic hz hc hp hr hcont).restrictScalars (𝕜 := ℝ)
  have hb := (Complex.reCLM.analyticAt _).fun_comp (ha.fun_comp (coords.analyticAt z))
  apply (hb.div_const (c := 2*π)).congr
  filter_upwards [Metric.isOpen_thickening.mem_nhds hz] with w hw
  exact (mean_eq_integral hw hcont hχ).symm

/-- The identity principle now applies without assuming analytic regularity
of the average. Local charts for the chord factor suffice. -/
theorem ovalGamma_segment_collar_zero_of_charts
    (hk : IsCompact K) (hconv : Convex ℝ K) (hint : (interior K).Nonempty)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
    (hper : Function.Periodic G (2*π)) (hρ : 0 < ρ) (hδ : ρ ≤ δ)
    (charts : SegmentJointCharts K (2*ρ) l u G)
    (hχ : ∀ v, v ∈ Icc (0:ℝ) (2*ρ) → χ v = 1) :
    ∀ z, Metric.infDist z K < 2*ρ → (meanRidge (ovalFamilyGamma K l u G χ) z).re = 0 :=
  ovalGamma_segment_collar_zero hk hconv hint hc hp hper
    (hχ 0 ⟨le_rfl,by positivity⟩) hρ
    (ovalGamma_segment_mean_analytic hc hp (by linarith) charts.continuousOn hχ)

#print axioms SegmentJointCharts.continuousOn
#print axioms SegmentJointCharts.continuousOn_real
#print axioms dist_lineProjection_le
#print axioms ovalGamma_segment_mean_analytic
#print axioms ovalGamma_segment_collar_zero_of_charts
end Wigner.Oval
