module
public import OvalExcessConverse
public import OvalFlatGeometry

@[expose] public section

/-! Necessity at a finite-order contact. Any null sequence of spectral excesses
on diverging dilates forces positivity on the polynomial subgraph. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior
open scoped Pointwise SchwartzMap

theorem wignerLp_total {h : ℝ} (hh : 0 < h) {f g : WaveSpace}
    (hi : Integrable (wignerLp h f g)) :
    (∫ z : ℂ, wignerLp h f g z) = inner ℂ g f := by
  have hm := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  have hp := hm.integrable_comp_of_integrable hi
  have hw : Integrable (Function.uncurry (wigner h f g)) := by
    simpa only [Function.comp_def, Function.uncurry, Complex.measurableEquivRealProd_symm_apply,
      wignerLp] using! hp
  have ht := wignerLp_marginal_ae hh f g hw
  rw [← hm.integral_comp' (wignerLp h f g), Measure.volume_eq_prod]
  simp_rw [Complex.measurableEquivRealProd_symm_apply,wignerLp]
  rw [integral_prod]
  case hf => exact hw
  rw [integral_congr_ae ht,L2.inner_def]
  simp only [RCLike.inner_apply]

variable {K : Set ℂ} {w : ℂ} {t : ℝ} {k : ℕ} {g : ℝ → ℝ}

/-- Pull back a bound on the real spectral edge to the squeezed tangent chart. -/
theorem flatPull_form_le (hc : IsCompact K) (w : ℂ) (t : ℝ) (k : ℕ) {T E : ℝ}
    (hT : 0 < T) (hE : localizationExcess (h := 1) zero_lt_one (hc.smul T) ≤ E)
    (f : WaveSpace) :
    (∫ z in flatPull K w t k T, wignerLp 1 f f z).re ≤ (1+E) * ‖f‖^2 := by
  have hs := div_pos hT (flatScale_pos k hT)
  have hb := ((localizationExcess_le_iff zero_lt_one (hc.smul T)).mp hE).2
    (affineWave hs (T • w) t f)
  rw [affineWave_integral,affineWave_norm] at hb
  exact hb

/-- Any upper errors tending to zero along diverging dilates force the exact
epigraph estimate on every wave whose Wigner function is integrable. -/
theorem flat_epigraph_le (hc : IsCompact K) (hk : k ≠ 0) (hg : HasContactGraph K w t k g)
    {T E : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hE : Tendsto E atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, localizationExcess (h := 1) zero_lt_one (hc.smul (T n)) ≤ E n)
    {f : WaveSpace} (hi : Integrable (wignerLp 1 f f)) :
    (∫ z in {z : ℂ | g 0 * z.re^k ≤ z.im}, wignerLp 1 f f z).re ≤ ‖f‖^2 := by
  have hl := ((flatPull_integral hc hk hg hi).comp hT).re
  have hr := (hE.const_add 1).mul_const (‖f‖^2)
  rw [add_zero,one_mul] at hr
  refine le_of_tendsto_of_tendsto hl hr ?_
  filter_upwards [hT.eventually (eventually_gt_atTop 0),hb] with n hn he
  exact flatPull_form_le hc w t k hn he f

/-- The form of the strict subgraph is positive on the same class of waves. -/
theorem flat_subgraph_nonneg (hc : IsCompact K) (hk : k ≠ 0) (hg : HasContactGraph K w t k g)
    {T E : ℕ → ℝ} (hT : Tendsto T atTop atTop) (hE : Tendsto E atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, localizationExcess (h := 1) zero_lt_one (hc.smul (T n)) ≤ E n)
    {f : WaveSpace} (hi : Integrable (wignerLp 1 f f)) :
    0 ≤ (∫ z in {z : ℂ | z.im < g 0 * z.re^k}, wignerLp 1 f f z).re := by
  have he := flat_epigraph_le hc hk hg hT hE hb hi
  have hm : MeasurableSet {z : ℂ | g 0 * z.re^k ≤ z.im} :=
    measurableSet_le (by fun_prop) Complex.continuous_im.measurable
  have ht := congrArg Complex.re (integral_add_compl hm hi)
  rw [wignerLp_total zero_lt_one hi,Complex.add_re,
    (show (inner ℂ f f).re = ‖f‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm)] at ht
  simp only [compl_ofPred,not_le] at ht
  linarith

/-- On the progression of the exponential criterion, every Schwartz test of
the strict polynomial subgraph is nonnegative. -/
theorem flat_subgraph_progression (hc : IsCompact K) (hk : k ≠ 0)
    (hg : HasContactGraph K w t k g)
    {a b c C : ℝ} (ha : 0 < a) (hc' : 0 < c)
    (hb : ∀ᶠ n : ℕ in atTop,
      localizationExcess (h := 1) zero_lt_one (hc.smul (√(a*n+b))) ≤ C * exp (-c*n))
    (f : 𝓢(ℝ,ℂ)) :
    0 ≤ (∫ z in {z : ℂ | z.im < g 0 * z.re^k}, wigner 1 f f z.re z.im).re := by
  have ht : Tendsto (fun n : ℕ => a*n+b) atTop atTop :=
    tendsto_atTop_add_const_right atTop b (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  have he : Tendsto (fun n : ℕ => C * exp (-c*n)) atTop (𝓝 0) := by
    have hn := tendsto_natCast_atTop_atTop.const_mul_atTop hc'
    simpa only [Function.comp_def, neg_mul, mul_zero] using
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hn)).const_mul C
  simpa only [wignerLp_schwartz] using flat_subgraph_nonneg hc hk hg
    (Real.tendsto_sqrt_atTop.comp ht) he hb (plane_wigner_integrable zero_lt_one f f)

/-- One negative subgraph test gives a fixed positive lower bound on the
physical excess of *every* sufficiently large dilate. -/
theorem flat_negative_forces_excess (hc : IsCompact K) (hk : k ≠ 0)
    (hg : HasContactGraph K w t k g) {f : WaveSpace} (hi : Integrable (wignerLp 1 f f))
    (hneg : (∫ z in {z : ℂ | z.im < g 0 * z.re^k}, wignerLp 1 f f z).re < 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ T : ℝ in atTop,
      d ≤ localizationExcess (h := 1) zero_lt_one (hc.smul T) := by
  let e := -(∫ z in {z : ℂ | z.im < g 0 * z.re^k}, wignerLp 1 f f z).re
  have he : 0 < e := neg_pos.mpr hneg
  let d := e / (2 * (1 + ‖f‖^2))
  have hd : 0 < d := by unfold d; positivity
  have hdp : d * (2 * (1 + ‖f‖^2)) = e := div_mul_cancel₀ _ (by positivity)
  have hm : MeasurableSet {z : ℂ | g 0 * z.re^k ≤ z.im} :=
    measurableSet_le (by fun_prop) Complex.continuous_im.measurable
  have ht := congrArg Complex.re (integral_add_compl hm hi)
  rw [wignerLp_total zero_lt_one hi,Complex.add_re,
    (show (inner ℂ f f).re = ‖f‖^2 from (norm_sq_eq_re_inner (𝕜 := ℂ) f).symm)] at ht
  simp only [compl_ofPred,not_le] at ht
  have hgt : (1 + d) * ‖f‖^2 <
      (∫ z in {z : ℂ | g 0 * z.re^k ≤ z.im}, wignerLp 1 f f z).re := by
    unfold e at hdp he
    linarith
  have hl := Complex.continuous_re.continuousAt.tendsto.comp (flatPull_integral hc hk hg hi)
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_gt_atTop 0,hl.eventually (lt_mem_nhds hgt)] with T hT hgt'
  by_contra! h
  exact (flatPull_form_le hc w t k hT h.le f).not_gt hgt'

#print axioms wignerLp_total
#print axioms flat_epigraph_le
#print axioms flat_subgraph_nonneg
#print axioms flat_subgraph_progression
#print axioms flat_negative_forces_excess
end Wigner.Oval
