module
public import CarrierQuadraticConverse
public import OvalAffineCovariance
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

/-! Paper I, Theorem 3.1. Vertical strips, including both half-lines and the
whole line, have upper form bound one. A compactly supported smooth wave
localized over any interior point attains that value exactly. -/
noncomputable section
namespace Wigner.NegativeCorrection
open Real Set Filter Topology Metric MeasureTheory Wigner.Fock Wigner.Oval
open scoped SchwartzMap ComplexConjugate

def unitSchwartzValues (K : Set ℂ) : Set ℝ :=
  {r | ∃ u : 𝓢(ℝ, ℂ), ‖u.toLp 2 (volume : Measure ℝ)‖ = 1 ∧
    (∫ z in K, wignerLp 1 (u.toLp 2) (u.toLp 2) z).re = r}

theorem strip_marginal {J : Set ℝ} (hJ : MeasurableSet J) {h : ℝ} (hh : 0 < h)
    (u v : 𝓢(ℝ, ℂ)) :
    (∫ z in {z : ℂ | z.re ∈ J}, wignerLp h (u.toLp 2) (v.toLp 2) z) =
    ∫ q in J, u q * conj (v q) := by
  let S := {z : ℂ | z.re ∈ J}
  have hm : MeasurableSet S := hJ.preimage Complex.continuous_re.measurable
  let g := S.indicator (wignerLp h (u.toLp 2) (v.toLp 2))
  have hg : Integrable g := (plane_wigner_integrable hh u v).indicator hm
  have mp := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hi : Integrable (fun p : ℝ × ℝ => g (Complex.mk p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    simpa only [Function.comp_def,Complex.measurableEquivRealProd_symm_apply] using
      mp.integrable_comp_of_integrable hg
  rw [← integral_indicator hm,← integral_indicator hJ]
  change (∫ z : ℂ, g z) = _
  rw [← mp.integral_comp' g,Measure.volume_eq_prod]
  simp only [Complex.measurableEquivRealProd_symm_apply]
  refine (integral_prod _ hi).trans ?_
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  by_cases hq : q ∈ J
  · simpa [g,S,Set.indicator,hq,wignerLp_schwartz] using
      wigner_marginal hh u v q
  · simp [g,S,Set.indicator,hq]

theorem schwartz_inner_self (u : 𝓢(ℝ,ℂ)) :
    (inner ℂ (u.toLp 2 (volume : Measure ℝ)) (u.toLp 2 volume)).re =
      ‖u.toLp 2 (volume : Measure ℝ)‖^2 := (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm

theorem strip_mass_le {J : Set ℝ} (hJ : MeasurableSet J) {h : ℝ} (hh : 0 < h)
    (u : 𝓢(ℝ, ℂ)) :
    (∫ z in {z : ℂ | z.re ∈ J}, wignerLp h (u.toLp 2) (u.toLp 2) z).re ≤
    ‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  rw [strip_marginal hJ hh]
  have hmul : Integrable (fun q : ℝ => u q * conj (u q)) := by
    have H := (u.memLp 2 two_ne_zero volume).integrable_mul
      (u.memLp 2 two_ne_zero volume).star
    simpa only [Pi.mul_def, Pi.star_def, Complex.star_def] using H
  have he : (∫ q, u q * conj (u q)).re = ‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
    rw [← schwartz_inner_self u, SchwartzMap.inner_toL2_toL2_eq u u volume]
    rfl
  have hr (μ : Measure ℝ) (hm : Integrable (fun q : ℝ => u q * conj (u q)) μ) :
      (∫ q, u q * conj (u q) ∂μ).re = ∫ q, (u q * conj (u q)).re ∂μ :=
    (integral_re hm).symm
  rw [← he, hr volume hmul, hr (volume.restrict J) hmul.integrableOn]
  have hnon : ∀ᵐ q : ℝ, 0 ≤ (u q * conj (u q)).re := ae_of_all _ fun q => by
    rw [Complex.mul_conj,Complex.ofReal_re]
    exact Complex.normSq_nonneg _
  exact setIntegral_le_integral hmul.re hnon

theorem exists_unit_schwartz_in {J : Set ℝ} (hi : (interior J).Nonempty) :
    ∃ u : 𝓢(ℝ, ℂ), ‖u.toLp 2 (volume : Measure ℝ)‖ = 1 ∧
      HasCompactSupport ⇑u ∧ Function.support ⇑u ⊆ J := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨r,hr,hrJ⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let b : ContDiffBump x := ⟨r/2,r,half_pos hr,half_lt_self hr⟩
  let v : 𝓢(ℝ, ℂ) := (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hv : v ≠ 0 := by
    intro h
    have he : (b x : ℂ) = 0 := congrArg (fun w : 𝓢(ℝ, ℂ) => w x) h
    rw [b.one_of_mem_closedBall (mem_closedBall_self b.rIn_pos.le),Complex.ofReal_one] at he
    exact one_ne_zero he
  let a := ‖v.toLp 2 (volume : Measure ℝ)‖
  have ha : 0 < a := by
    apply norm_pos_iff.mpr
    intro he
    apply hv
    apply SchwartzMap.injective_toLp two_ne_zero volume
    change v.toLp 2 (volume : Measure ℝ) = (0 : 𝓢(ℝ, ℂ)).toLp 2 _
    rw [he,← SchwartzMap.toLpCLM_apply (𝕜:=ℂ),map_zero]
  refine ⟨(↑(a⁻¹) : ℂ) • v,?_,?_,?_⟩
  · rw [← SchwartzMap.toLpCLM_apply (𝕜:=ℂ),map_smul,norm_smul,
      Complex.norm_of_nonneg (inv_pos.mpr ha).le]
    exact inv_mul_cancel₀ ha.ne'
  · have hc : HasCompactSupport ⇑v := b.hasCompactSupport.comp_left Complex.ofReal_zero
    exact hc.comp_left (g := fun z : ℂ => (↑(a⁻¹) : ℂ) • z) (smul_zero _)
  · intro y hy
    apply hrJ
    by_contra h
    have hb := b.zero_of_le_dist (x:=y) (le_of_not_gt h)
    apply hy
    change (↑(a⁻¹) : ℂ) * (b y : ℂ) = 0
    rw [hb,Complex.ofReal_zero,mul_zero]

theorem strip_attains_one {J : Set ℝ} (hJ : MeasurableSet J) (hi : (interior J).Nonempty) :
    ∃ u : 𝓢(ℝ,ℂ), ‖u.toLp 2 (volume : Measure ℝ)‖ = 1 ∧ ∀ h : ℝ, 0 < h →
      (∫ z in {z : ℂ | z.re ∈ J}, wignerLp h (u.toLp 2) (u.toLp 2) z).re = 1 := by
  obtain ⟨u,hu,_,hs⟩ := exists_unit_schwartz_in hi
  refine ⟨u,hu,?_⟩
  intro h hh
  rw [strip_marginal hJ hh]
  have he : (∫ q in J, u q * conj (u q)) = inner ℂ (u.toLp 2 (volume : Measure ℝ))
      (u.toLp 2 volume) := by
    rw [SchwartzMap.inner_toL2_toL2_eq u u volume,← integral_indicator hJ]
    apply integral_congr_ae
    filter_upwards with q
    rw [RCLike.inner_apply]
    by_cases hq : q ∈ J
    · exact Set.indicator_of_mem hq _
    · have hz : u q = 0 := not_ne_iff.mp (fun h => hq (hs h))
      simp [hq,hz]
  rw [he,schwartz_inner_self u,hu,one_pow]

theorem strip_greatest {J : Set ℝ} (hJ : MeasurableSet J) (hi : (interior J).Nonempty) :
    IsGreatest (unitSchwartzValues {z : ℂ | z.re ∈ J}) 1 := by
  obtain ⟨u,hu,he⟩ := strip_attains_one hJ hi
  refine ⟨⟨u,hu,he 1 one_pos⟩,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  exact (strip_mass_le hJ one_pos v).trans_eq (by rw [hv,one_pow])

#print axioms strip_mass_le
#print axioms strip_attains_one
#print axioms strip_greatest
open scoped ContDiff

theorem compact_waveTranslate (h : ℝ) (w : ℂ) {u : 𝓢(ℝ,ℂ)} (hc : HasCompactSupport ⇑u) :
    ∃ v : 𝓢(ℝ,ℂ), HasCompactSupport ⇑v ∧
      v.toLp 2 (volume : Measure ℝ) = waveTranslate h w (u.toLp 2) := by
  let g (x : ℝ) := conj (oscillation h w.im (x-w.re/2)) * u (x-w.re)
  have hg : HasCompactSupport g := by
    have hs : HasCompactSupport (fun x : ℝ => u (x-w.re)) := by
      simp only [sub_eq_add_neg]
      exact hc.comp_homeomorph (Homeomorph.addRight (-w.re))
    exact HasCompactSupport.mul_left (f := fun x : ℝ => conj (oscillation h w.im (x-w.re/2))) hs
  have hd : ContDiff ℝ ∞ g := by
    have hu : ContDiff ℝ ∞ u := u.smooth ⊤
    have ho : ContDiff ℝ ∞ (fun x : ℝ => Wigner.Fock.oscillation h w.im (x-w.re/2)) := by
      have hcast : ContDiff ℝ ∞ (fun x : ℝ => ((w.im * (x-w.re/2)/h : ℝ):ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (by fun_prop :
          ContDiff ℝ ∞ (fun x : ℝ => w.im * (x-w.re/2)/h))
      unfold Wigner.Fock.oscillation
      exact (hcast.neg.mul (show ContDiff ℝ ∞ (fun _ : ℝ => Complex.I) from contDiff_const)).cexp
    exact (Complex.conjCLE.contDiff.comp ho).mul (hu.comp (by fun_prop :
      ContDiff ℝ ∞ (fun x : ℝ => x-w.re)))
  let v := hg.toSchwartzMap hd
  refine ⟨v,hg,?_⟩
  apply Lp.ext
  have he : ∀ᵐ x : ℝ, (u.toLp 2 (volume : Measure ℝ)) (x-w.re) = u (x-w.re) :=
    (measurePreserving_sub_right volume w.re).quasiMeasurePreserving.ae_eq_comp
      (u.coeFn_toLp two_ne_zero volume)
  filter_upwards [v.coeFn_toLp two_ne_zero volume, waveTranslate_ae h w (u.toLp 2), he]
    with x hv ht hx
  rw [hv,ht,hx]
  rfl

theorem translated_integral (K : Set ℂ) (hK : MeasurableSet K) (w : ℂ) (u : WaveSpace) :
    (∫ z in K, wignerLp 1 (waveTranslate 1 w u) (waveTranslate 1 w u) z) =
      ∫ z, K.indicator (fun _ : ℂ => wignerLp 1 u u z) (w+z) := by
  rw [← integral_indicator hK,← integral_add_left_eq_self _ w]
  apply integral_congr_ae
  filter_upwards with z
  simp only [indicator,wignerLp_waveTranslate]

theorem translated_interior_limit {K : Set ℂ} (hK : MeasurableSet K)
    (w : ℝ → ℂ) (hw : ∀ z : ℂ, ∀ᶠ t in atTop, w t + z ∈ K)
    (u : 𝓢(ℝ,ℂ)) :
    Tendsto (fun t => (∫ z in K, wignerLp 1 (waveTranslate 1 (w t) (u.toLp 2))
      (waveTranslate 1 (w t) (u.toLp 2)) z).re) atTop (𝓝 (‖u.toLp 2 (volume : Measure ℝ)‖^2)) := by
  let W := wignerLp 1 (u.toLp 2) (u.toLp 2)
  have hW : Integrable W := plane_wigner_integrable one_pos u u
  have he : (∫ z, W z).re = ‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
    rw [wignerLp_total one_pos hW,schwartz_inner_self u]
  have H : Tendsto (fun t => ∫ z, ((fun z => w t + z) ⁻¹' K).indicator W z)
      atTop (𝓝 (∫ z, W z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖W z‖)
    · exact Eventually.of_forall fun t => hW.aestronglyMeasurable.indicator (hK.preimage (by fun_prop))
    · exact Eventually.of_forall fun _ => ae_of_all _ fun z => norm_indicator_le_norm_self W z
    · exact hW.norm
    · apply ae_of_all
      intro z
      apply tendsto_const_nhds.congr'
      filter_upwards [hw z] with t ht
      exact (Set.indicator_of_mem (show z ∈ (fun z => w t + z) ⁻¹' K from ht) W).symm
  rw [← he]
  simp_rw [translated_integral K hK]
  exact H.re

theorem translated_interior_test {K : Set ℂ} (hK : MeasurableSet K)
    (w : ℝ → ℂ) (hw : ∀ z : ℂ, ∀ᶠ t in atTop, w t + z ∈ K) {b : ℝ} (hb : b < 1) :
    ∃ v : 𝓢(ℝ,ℂ), HasCompactSupport ⇑v ∧ ‖v.toLp 2 (volume : Measure ℝ)‖ = 1 ∧
      b < (∫ z in K, wignerLp 1 (v.toLp 2) (v.toLp 2) z).re := by
  obtain ⟨u,hu,hc,_⟩ := exists_unit_schwartz_in (J := univ)
    (by rw [interior_univ]; exact univ_nonempty)
  have ht := translated_interior_limit hK w hw u
  rw [hu,one_pow] at ht
  obtain ⟨t,ht⟩ := (ht.eventually_const_lt hb).exists
  obtain ⟨v,hv,he⟩ := compact_waveTranslate 1 (w t) hc
  exact ⟨v,hv,by rw [he,LinearIsometry.norm_map,hu],by rw [he]; exact ht⟩

theorem epigraph_test {f : ℝ → ℝ} (hf : Measurable f) {b : ℝ} (hb : b < 1) :
    ∃ v : 𝓢(ℝ,ℂ), HasCompactSupport ⇑v ∧ ‖v.toLp 2 (volume : Measure ℝ)‖ = 1 ∧
      b < (∫ z in {z : ℂ | f z.re ≤ z.im}, wignerLp 1 (v.toLp 2) (v.toLp 2) z).re := by
  apply translated_interior_test (measurableSet_le (hf.comp Complex.continuous_re.measurable)
    Complex.continuous_im.measurable) (fun t : ℝ => (t:ℂ)*Complex.I) _ hb
  intro z
  filter_upwards [eventually_ge_atTop (f z.re - z.im)] with t ht
  change f ((↑t * Complex.I + z).re) ≤ (↑t * Complex.I + z).im
  simp only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,zero_add,
    Complex.add_im,Complex.mul_I_im,Complex.ofReal_re]
  exact sub_le_iff_le_add.mp ht

theorem quadratic_epigraph_supremum {a : ℝ} (ha : 0 ≤ a) (b c : ℝ) :
    IsLUB (unitSchwartzValues {z : ℂ | a*z.re^2 + b*z.re + c ≤ z.im}) 1 := by
  constructor
  · rintro _ ⟨u,hu,rfl⟩
    exact (quadratic_epigraph_le ha b c (plane_wigner_integrable one_pos u u)).trans_eq
      (by rw [hu,one_pow])
  · intro d hd
    by_contra! h
    obtain ⟨v,_,hv,hv'⟩ := epigraph_test
      (f := fun x : ℝ => a*x^2 + b*x + c) (by fun_prop) h
    exact hv'.not_ge (hd ⟨v,hv,rfl⟩)

#print axioms compact_waveTranslate
#print axioms translated_interior_limit
#print axioms epigraph_test
#print axioms quadratic_epigraph_supremum
end Wigner.NegativeCorrection
