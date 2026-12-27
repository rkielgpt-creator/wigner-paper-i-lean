module
public import ExteriorRadonSegment
public import ExteriorRadonInversion

@[expose] public section

/-! Physical inversion on moving segments. The common-strip chart embeds in
the local chart. To avoid any uniform centered interval, use the signed-polar
integrability of the Fourier pair on almost every line and identify the
actual physical pair there before averaging. -/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology Wigner.Strip.Interior FourierTransform
open scoped SchwartzMap ContDiff

variable {K V W : Set ℂ} {R δ ε a b t : ℝ} {g : ℂ → ℂ}
    {φ : ℂ → ℂ} {l u : ℝ → ℝ} {G : ℝ → ℂ → ℂ}

/-- The old common-strip hypotheses and the local projection hypotheses
share one set of physical line bounds. -/
theorem segmentRampChart_of_rampChart (h : RampChart R δ ε V W K t a b g) :
    SegmentRampChart R δ ε V W K t a b g :=
  ⟨h.width, h.error, h.convex, h.opened,
    fun y hy => h.inner y (Icc_subset_Icc h.left h.right hy),
    h.outer, h.order, by linarith [h.left,h.right], h.analytic, h.close, h.real, h.chord⟩

/-- Identify the physical response with the complementary Fourier pair
whenever the signed-polar integrand on this line is absolutely integrable. -/
theorem SegmentRampChart.ramp_pair (h : SegmentRampChart R δ ε V W K t a b g)
    (hk : IsCompact K) (hp : lineProjection t '' K = Icc a b)
    (hi : Integrable φ) {B : ℝ} (hB : 0 ≤ B) (hb : ∀ q, ‖radonSlice φ t q‖ ≤ B)
    (hf : Integrable (fun r : ℝ => (|r| : ℝ) *
      (𝓕 (chordSlice K t) r * 𝓕 (radonSlice φ t) (-r)))) :
    (∫ q, lineResponse K t a b g q * radonSlice φ t q) = betaPair K φ t := by
  let P := radonSlice φ t
  let F := fun r : ℝ => (|r| : ℝ) * (𝓕 (chordSlice K t) r * 𝓕 P (-r))
  let D := fun s r : ℝ => (Real.exp (-(2*π*s*|r|)) : ℂ) * F r
  have hd : Tendsto (fun s => ∫ r, D s r) (𝓝[>] 0) (𝓝 (∫ r, F r)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun r => ‖F r‖) ?_ ?_ hf.norm ?_
    · filter_upwards with s
      exact (show Continuous (fun r : ℝ => (Real.exp (-(2*π*s*|r|)) : ℂ))
        by fun_prop).aestronglyMeasurable.mul hf.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : 0 < s := hs
      filter_upwards with r
      rw [show D s r = _ * F r from rfl, norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    · filter_upwards with r
      have hct : Continuous (fun s => D s r) :=
        (show Continuous (fun s : ℝ => (Real.exp (-(2*π*s*|r|)) : ℂ)) by fun_prop).mul continuous_const
      simpa [D] using (hct.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hP : Integrable P := radonSlice_integrable hi t
  have hL : Integrable (chordSlice K t) := radonSlice_integrable
    ((integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)) t
  refine tendsto_nhds_unique (h.whole_chordRamp hk hp hP hB hb) ?_
  apply (tendsto_const_nhds.sub ((hd.const_mul (2 * (π:ℂ))).const_mul ((2:ℂ)⁻¹))).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have he : (∫ r, D s r) = (2 * (π:ℂ))⁻¹ * ∫ q, chordRamp s K t q * P q := by
    refine Eq.trans ?_ (abelLine_convolution hs hL hP)
    apply integral_congr_ae
    filter_upwards with r
    unfold D F
    ring
  have hπ : 2 * (π : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne')
  have hr : Integrable (fun q => chordRamp s K t q * P q) :=
    (abelLine_convolution_integrable hs hL hP).2.2.2
  rw [he, mul_inv_cancel_left₀ hπ, ← integral_const_mul,
    ← integral_sub hP (hr.const_mul _)]
  simp only [P, sub_mul, one_mul, mul_assoc]

#print axioms segmentRampChart_of_rampChart
#print axioms SegmentRampChart.ramp_pair

section
variable (hk : IsCompact K)
    (hc : ∀ t, ∃ V W, SegmentRampChart R δ ε V W K t (l t) (u t) (G t))
    (hp : ∀ t, lineProjection t '' K = Icc (l t) (u t))
include hk hc hp

theorem segmentResponse_measurable :
    Measurable (fun p : ℝ × ℝ => lineResponse K p.1 (l p.1) (u p.1) (G p.1) p.2) := by
  have hw (t : ℝ) : l t ≤ u t := by
    obtain ⟨_, _, h⟩ := hc t
    exact h.order.le
  have hproj : Continuous (Function.uncurry lineProjection) := by
    unfold Function.uncurry lineProjection
    fun_prop
  have hl : Continuous l := by
    have he : l = fun t => sInf (lineProjection t '' K) := by
      funext t
      rw [hp, csInf_Icc (hw t)]
    rw [he]
    exact hk.continuous_sInf hproj
  have hu : Continuous u := by
    have he : u = fun t => sSup (lineProjection t '' K) := by
      funext t
      rw [hp, csSup_Icc (hw t)]
    rw [he]
    exact hk.continuous_sSup hproj
  let F := fun (s : ℝ) (p : ℝ × ℝ) =>
    if p.2 ∈ Ioo (l p.1) (u p.1) then 1 - (2 : ℂ)⁻¹ * chordRamp s K p.1 p.2
    else (exteriorBeta K p.1 p.2 : ℂ)
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ∈ Ioo (l p.1) (u p.1)} :=
    (measurableSet_lt (hl.measurable.comp measurable_fst) measurable_snd).inter
      (measurableSet_lt measurable_snd (hu.measurable.comp measurable_fst))
  have hm (s : ℝ) : StronglyMeasurable (F s) :=
    (Measurable.ite hs (measurable_const.sub (measurable_const.mul
      (measurable_chordRamp_joint hk.measurableSet s).measurable))
      (exteriorBeta_measurable hk.measurableSet).complex_ofReal).stronglyMeasurable
  refine (stronglyMeasurable_of_tendsto (𝓝[>] (0 : ℝ)) hm ?_).measurable
  apply tendsto_pi_nhds.mpr
  intro p
  obtain ⟨_, _, h⟩ := hc p.1
  by_cases hx : p.2 ∈ Ioo (l p.1) (u p.1)
  · simp only [F, lineResponse, ite_eq_left hx]
    exact interior_chordRamp_limit h.convex h.opened (h.analytic.mono h.sub)
      (h.mem_segment (left_mem_Icc.mpr h.order.le))
      (h.mem_segment (right_mem_Icc.mpr h.order.le)) h.real h.chord hx
  · simp only [F, lineResponse, ite_eq_right hx]
    exact tendsto_const_nhds

/-- Absolute plane integrability and the plane-to-line pairing use the
same local chart bound against the projected absolute test. -/
theorem segmentResponse_fubini {M T : ℝ} (hi : Integrable φ) (hm : Measurable φ)
    (hM : ∀ z, ‖φ z‖ ≤ M) (hT : ∀ z, φ z ≠ 0 → ‖z‖ ≤ T) :
    let b := fun t => lineResponse K t (l t) (u t) (G t)
    Integrable (fun p : ℝ × ℂ => b p.1 (lineProjection p.1 p.2) * φ p.2)
        ((volume.restrict (Ioc 0 (2*π))).prod volume) ∧
      (∫ z, lineResponseMean K l u G z * φ z) =
        (2 * (π:ℂ))⁻¹ * ∫ t in Ioc 0 (2*π), ∫ q, b t q * radonSlice φ t q := by
  intro b
  let F := fun t z => b t (lineProjection t z) * φ z
  have he (z : ℂ) : ‖absTest φ z‖ = ‖φ z‖ := Complex.norm_of_nonneg (norm_nonneg _)
  obtain ⟨B,hB,hP⟩ := bounded_radonSlice_family (φ := absTest φ) hi.norm.ofReal
    (fun z => (he z).trans_le (hM z)) (fun z hz => hT z (fun h => hz (by simp [absTest, h])))
  let C := rampFarBound R δ ε * (∫ z, ‖absTest φ z‖) + B * rampNearBound R δ ε
  have hbm := segmentResponse_measurable hk hc hp
  have htest (t : ℝ) : Integrable (F t) ∧ (∫ z, ‖F t z‖) ≤ C ∧
      (∫ z, F t z) = ∫ q, b t q * radonSlice φ t q := by
    obtain ⟨_,_,h⟩ := hc t
    obtain ⟨hiP, huP, hbP⟩ := hP t
    obtain ⟨hi',hu'⟩ := h.response_test_bound hk (hp t) hiP hB hbP
    have hb : Measurable (b t) := hbm.comp (measurable_const.prodMk measurable_id)
    obtain ⟨hI,heI,hpair⟩ := projected_abs_pair t hi hb hm hi'
    have hR := h.radius
    have hd := h.width
    have hε := h.error
    have hfar : 0 ≤ rampFarBound R δ ε := by unfold rampFarBound; positivity
    exact ⟨hI, heI.trans_le (hu'.trans (add_le_add (mul_le_mul_of_nonneg_left huP hfar)
      le_rfl)), hpair⟩
  have hproj : Continuous (fun p : ℝ × ℂ => (p.1, lineProjection p.1 p.2)) := by
    unfold lineProjection
    fun_prop
  have hf : StronglyMeasurable (Function.uncurry F) :=
    ((hbm.comp hproj.measurable).mul (hm.comp measurable_snd)).stronglyMeasurable
  have hI : Integrable (Function.uncurry F) ((volume.restrict (Ioc 0 (2*π))).prod volume) := by
    apply (integrable_prod_iff hf.aestronglyMeasurable).mpr
    refine ⟨Eventually.of_forall (fun t => (htest t).1), ?_⟩
    have hμ : IntegrableOn (fun _ => C) (Ioc 0 (2*π)) := integrableOn_const
    have hmass : StronglyMeasurable (fun t => ∫ z, ‖F t z‖) :=
      StronglyMeasurable.integral_prod_right (f := fun t z => ‖F t z‖) hf.norm
    refine Integrable.mono' hμ hmass.aestronglyMeasurable (Eventually.of_forall ?_)
    intro t
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact (htest t).2.1
  refine ⟨hI, ?_⟩
  have hswap := integral_integral_swap (f := F) hI
  simp only [F, b, integral_mul_const] at hswap
  simp only [lineResponseMean, mul_assoc, integral_const_mul]
  rw [← hswap]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  exact (htest t).2.2

#print axioms segmentResponse_measurable
#print axioms segmentResponse_fubini

/-- Periodicity follows from uniqueness of the integrated Abel limit.
The analytic charts themselves need no periodicity assumption. -/
theorem segmentResponse_pair (hφ : ContDiff ℝ ∞ φ) (hsupp : HasCompactSupport φ) :
    (∫ z, lineResponseMean K l u G z * φ z) = ∫ z in Kᶜ, φ z := by
  have hi : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hsupp
  have hf : Integrable (𝓕 φ) := by
    let ψ := hsupp.toSchwartzMap hφ
    change Integrable (𝓕 (ψ : ℂ → ℂ))
    rw [← SchwartzMap.fourier_coe]
    exact (𝓕 ψ).integrable
  obtain ⟨M,hM⟩ := hsupp.exists_bound_of_continuous hφ.continuous
  obtain ⟨T,hT⟩ := hsupp.isCompact.isBounded.exists_norm_le
  have hb (z : ℂ) (hz : φ z ≠ 0) := hT z (subset_tsupport φ hz)
  obtain ⟨B,hB,hP⟩ := bounded_radonSlice_family hi hM hb
  let Y := fun t => ∫ q, lineResponse K t (l t) (u t) (G t) q * radonSlice φ t q
  have hper : Function.Periodic Y (2*π) := by
    have ht (t : ℝ) : Tendsto
        (fun s => ∫ q, (1 - (2:ℂ)⁻¹ * chordRamp s K t q) * radonSlice φ t q)
        (𝓝[>] 0) (𝓝 (Y t)) := by
      obtain ⟨_,_,h⟩ := hc t
      exact h.whole_chordRamp hk (hp t) (hP t).1 hB (hP t).2.2
    intro t
    have h := ht (t+2*π)
    have he (a : ℂ → ℂ) : radonSlice a (t+2*π) = radonSlice a t := by
      funext x
      simp only [radonSlice, ray, (periodic_circleMap 0 1) t]
    simp only [chordRamp, chordSlice, he] at h
    exact tendsto_nhds_unique h (ht t)
  have hturn := hper.intervalIntegral_add_eq (-π) 0
  rw [show -π + 2*π = π by ring, zero_add,
    intervalIntegral.integral_of_le (by linarith [pi_pos] : -π ≤ π),
    integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π)] at hturn
  have ha : Integrable (K.indicator fun _ => (1:ℂ)) :=
    (integrable_indicator_iff hk.measurableSet).mpr (integrableOn_const hk.measure_lt_top.ne)
  have hs := (filtered_radon ha hφ.continuous hi hf).1
  have he : Y =ᵐ[volume.restrict (Ioo (-π) π)] betaPair K φ := by
    filter_upwards [hs] with t ht
    obtain ⟨_,_,h⟩ := hc t
    exact h.ramp_pair hk (hp t) hi hB (hP t).2.2 ht
  refine (segmentResponse_fubini hk hc hp hi hφ.continuous.measurable hM hb).2.trans ?_
  change (2 * (π:ℂ))⁻¹ * (∫ t in Ioc 0 (2*π), Y t) = _
  rw [← hturn, integral_congr_ae he]
  exact (radon_complement hk.measurableSet hk.measure_lt_top.ne hφ.continuous hi hf).2

#print axioms segmentResponse_pair

/-- Compact indicators give both local integrability of the complex mean
and the angular integrability needed to take real parts. -/
theorem segmentResponse_compact {S : Set ℂ} (hS : IsCompact S) :
    IntegrableOn (lineResponseMean K l u G) S ∧
    (∀ᵐ z : ℂ, z ∈ S → IntegrableOn
      (fun t => lineResponse K t (l t) (u t) (G t) (lineProjection t z)) (Ioc 0 (2*π))) := by
  let χ := S.indicator fun _ => (1:ℂ)
  obtain ⟨T,hT⟩ := hS.isBounded.exists_norm_le
  have hi : Integrable χ :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  have hm : Measurable χ := measurable_const.indicator hS.measurableSet
  have hχ (z : ℂ) : ‖χ z‖ ≤ 1 := by
    by_cases hz : z ∈ S <;> simp [χ,hz]
  have hs (z : ℂ) (hz : χ z ≠ 0) : ‖z‖ ≤ T :=
    hT z (by_contra fun h => hz (indicator_of_notMem h _))
  have hI := (segmentResponse_fubini hk hc hp hi hm hχ hs).1
  constructor
  · apply (integrable_indicator_iff hS.measurableSet).mp
    apply (hI.integral_prod_right.const_mul ((2 * (π:ℂ))⁻¹)).congr
    filter_upwards with z
    by_cases hz : z ∈ S <;> simp [lineResponseMean, χ, hz]
  · filter_upwards [hI.prod_left_ae] with z hz hmem
    simpa [IntegrableOn, χ, hmem] using hz

/-- Global unsplit inversion from charts that need extend only around
their own projection segment. -/
theorem segmentResponseMean_eq_indicator_ae :
    lineResponseMean K l u G =ᵐ[volume] (Kᶜ.indicator fun _ => (1:ℂ)) := by
  have hli : LocallyIntegrable (lineResponseMean K l u G) volume :=
    locallyIntegrable_iff.mpr (fun _ hS => (segmentResponse_compact hk hc hp hS).1)
  apply ae_eq_of_integral_contDiff_smul_eq hli
    ((locallyIntegrable_const _).indicator hk.measurableSet.compl)
  intro f hf hfs
  let ψ : ℂ → ℂ := fun z => (f z : ℂ)
  have hd : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp hf
  have hs : HasCompactSupport ψ := hfs.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  have he (z : ℂ) : f z • lineResponseMean K l u G z = lineResponseMean K l u G z * ψ z := by
    rw [Complex.real_smul, mul_comm]
  simp_rw [he, segmentResponse_pair hk hc hp hd hs]
  rw [← integral_indicator hk.measurableSet.compl]
  apply integral_congr_ae
  filter_upwards with z
  by_cases h : z ∈ Kᶜ <;> simp [h, Complex.real_smul, ψ]

theorem segmentResponse_radon_ae :
    ∀ᵐ z : ℂ,
      (∫ t in (0:ℝ)..2*π, (lineResponse K t (l t) (u t) (G t) (lineProjection t z)).re) /
        (2*π) = Kᶜ.indicator (fun _ => (1 : ℝ)) z := by
  have h (n : ℕ) := (segmentResponse_compact hk hc hp (isCompact_closedBall (0:ℂ) n)).2
  filter_upwards [segmentResponseMean_eq_indicator_ae hk hc hp,
    ae_all_iff.mpr h] with z hz hzi
  obtain ⟨n,hn⟩ := exists_nat_gt (dist z 0)
  have hi := hzi n (Metric.mem_closedBall.mpr hn.le)
  let f := fun t => lineResponse K t (l t) (u t) (G t) (lineProjection t z)
  have hr : (∫ t in Ioc 0 (2*π), (f t).re) = (∫ t in Ioc 0 (2*π), f t).re :=
    integral_re hi
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ 2*π), hr, div_eq_inv_mul]
  have he : (lineResponseMean K l u G z).re =
      (2*π)⁻¹ * (∫ t in Ioc 0 (2*π), f t).re := by
    rw [← Complex.re_ofReal_mul]
    push_cast
    rfl
  rw [← he, hz]
  by_cases h : z ∈ Kᶜ <;> simp [h]

theorem segmentResponse_radon_exterior_ae {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᵐ z : ℂ, ρ ≤ Metric.infDist z K →
      (∫ t in (0:ℝ)..2*π, (lineResponse K t (l t) (u t) (G t) (lineProjection t z)).re) /
        (2*π) = 1 := by
  filter_upwards [segmentResponse_radon_ae hk hc hp] with z hz hd
  have hout : z ∈ Kᶜ := fun h => (hρ.trans_le hd).ne' (Metric.infDist_zero_of_mem h)
  rw [hz, indicator_of_mem hout]

#print axioms segmentResponse_compact
#print axioms segmentResponseMean_eq_indicator_ae
#print axioms segmentResponse_radon_ae
#print axioms segmentResponse_radon_exterior_ae
end
end Wigner.Fock
