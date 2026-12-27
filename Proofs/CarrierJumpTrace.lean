module
public import CarrierJump
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star

@[expose] public section

/-! # Support gaps and continuous boundary traces, Paper I, Lemma 3.3 -/
noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology MeasureTheory
open scoped Real

theorem cauchyH_holo_gap {h : ℝ → ℂ} (hi : Integrable h) {z : ℂ}
    (hg : ∀ᶠ y in 𝓝 z.re, h y = 0) : DifferentiableAt ℂ (cauchyH h) z := by
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hg
  let δ := r / 2
  have hd : 0 < δ := half_pos hr
  have hs : {w : ℂ | |w.re - z.re| < δ} ∈ 𝓝 z :=
    (isOpen_lt (Complex.continuous_re.sub continuous_const).abs continuous_const).mem_nhds
      (by simpa using hd)
  have hbound (y : ℝ) (hy : h y ≠ 0) (w : ℂ) (hw : |w.re-z.re| < δ) :
      δ ≤ ‖(y:ℂ)-w‖ := by
    have hlow : r ≤ |y - z.re| := by
      apply le_of_not_gt
      exact fun hlt => hy (hball (by rwa [Real.dist_eq]))
    have hb := Complex.abs_re_le_norm ((y:ℂ) - w)
    rw [Complex.sub_re, Complex.ofReal_re] at hb
    have htr : |y-z.re| ≤ |y-w.re| + |w.re-z.re| := by
      simpa using abs_add_le (y-w.re) (w.re-z.re)
    unfold δ at *
    linarith
  let F (w : ℂ) (y : ℝ) := h y / ((y:ℂ)-w)
  let G (w : ℂ) (y : ℝ) := h y / ((y:ℂ)-w)^2
  have hf (w) : AEStronglyMeasurable (F w) volume :=
    (hi.aemeasurable.div (by fun_prop)).aestronglyMeasurable
  have hg : AEStronglyMeasurable (G z) volume :=
    (hi.aemeasurable.div (by fun_prop)).aestronglyMeasurable
  have hin : Integrable (F z) := by
    refine (hi.norm.div_const δ).mono' (hf z) ?_
    filter_upwards with y
    by_cases hy : h y = 0
    · simp [F,hy]
    unfold F
    rw [norm_div]
    exact div_le_div_of_nonneg_left (norm_nonneg _) hd (hbound y hy z (by simpa using hd))
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
    hs (Eventually.of_forall hf) hin hg ?_
    (hi.norm.div_const (δ^2)) ?_).2.differentiableAt
  · filter_upwards with y w hw
    by_cases hy : h y = 0
    · simp [G,hy]
    unfold G
    rw [norm_div, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ hd.le (hbound y hy w hw) _)
  · filter_upwards with y w hw
    by_cases hy : h y = 0
    · simpa only [F, G, hy, zero_div] using! hasDerivAt_const w (0 : ℂ)
    have he : (y:ℂ) - w ≠ 0 := norm_pos_iff.mp (hd.trans_le (hbound y hy w hw))
    simpa only [F, G, zero_mul, mul_neg, mul_one, sub_neg_eq_add, zero_add] using!
      (hasDerivAt_const w (h y)).div ((hasDerivAt_id' w).const_sub (y : ℂ)) he

theorem cauchy_jump_trace {h : ℝ → ℂ} {x B : ℝ} (hm : Measurable h)
    (hb : ∀ y, ‖h y‖ ≤ B) (hi : Integrable h) (hx : ContinuousAt h x)
    {U L : ℂ → ℂ} (hu : ContinuousAt U (x : ℂ)) (hl : ContinuousAt L (x : ℂ))
    (hU : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → U z = cauchyH h z)
    (hL : ∀ᶠ z in 𝓝 (x : ℂ), z.im < 0 → L z = cauchyH h z) :
    (U x - L x) / (2 * Real.pi * Complex.I) = h x := by
  have hp : Tendsto (fun v : ℝ => (x:ℂ) + (v:ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have hc : Continuous (fun v : ℝ => (x:ℂ) + (v:ℂ) * Complex.I) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  have hn : Tendsto (fun v : ℝ => (x:ℂ) - (v:ℂ) * Complex.I)
      (𝓝[>] 0) (𝓝 (x:ℂ)) := by
    have hc : Continuous (fun v : ℝ => (x:ℂ) - (v:ℂ) * Complex.I) := by fun_prop
    simpa using (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  refine tendsto_nhds_unique ?_ (cauchy_jump hm hb hi hx)
  refine (((hu.tendsto.comp hp).sub (hl.tendsto.comp hn)).div_const _).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hp.eventually hU, hn.eventually hL] with v hv h₁ h₂
  have hv' : 0 < v := hv
  simp only [Function.comp_apply, h₁ (by simpa using hv'), h₂ (by simpa using hv')]

#print axioms cauchyH_holo_gap
#print axioms cauchy_jump_trace
end Wigner.NegativeCorrection
