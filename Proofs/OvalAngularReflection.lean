module
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Complex.CauchyIntegral

@[expose] public section

/-! Local Schwarz reflection at a real trace when the interior derivative
has a finite limit at each nearby boundary point. -/
noncomputable section
namespace Wigner.Oval
open Set Filter Topology ComplexConjugate Metric Complex

variable {f : ℂ → ℂ} {a : ℝ} {q : ℂ}

private lemma complex_of_real_derivWithin {z : ℂ} {s : Set ℂ}
    (h : HasFDerivWithinAt f (q • (1 : ℂ →L[ℝ] ℂ)) s z) :
    HasDerivWithinAt f q s z := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt]
  exact h.of_restrictScalars ℝ (restrictScalars_toSpanSingleton q)

/-- Take the derivative up to the real line. Continuity and differentiability
in this statement are only required from the upper side. -/
theorem angular_upper_derivWithin
    (hd : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), DifferentiableAt ℂ f z)
    (hc : ∀ᶠ t : ℝ in 𝓝 a, ContinuousWithinAt f {z | 0 < z.im} (t : ℂ))
    (hl : Tendsto (deriv f) (𝓝[{z | 0 < z.im}] (a : ℂ)) (𝓝 q)) :
    HasDerivWithinAt f q {z | 0 ≤ z.im} (a : ℂ) := by
  let H := {z : ℂ | 0 < z.im}
  have hc' := (continuous_re.continuousAt (x := (a : ℂ))).tendsto.eventually hc
  obtain ⟨r,hr,hball⟩ := nhds_basis_closedBall.eventually_iff.mp
    ((eventually_nhdsWithin_iff.mp hd).and hc')
  let U := ball (a : ℂ) r ∩ H
  have hH : closure H = {z : ℂ | 0 ≤ z.im} := closure_setOfPred_lt_im 0
  have hD (z : ℂ) (hz : z ∈ U) : DifferentiableAt ℂ f z :=
    (hball (ball_subset_closedBall hz.1)).1 hz.2
  have hC (z : ℂ) (hz : z ∈ closure U) : ContinuousWithinAt f U z := by
    have hz' := closure_inter_subset_inter_closure _ _ hz
    have hb := closure_ball_subset_closedBall hz'.1
    have hge : 0 ≤ z.im := show z ∈ {z : ℂ | 0 ≤ z.im} from hH ▸ hz'.2
    rcases hge.eq_or_lt with h | h
    · have he : (z.re : ℂ) = z := Complex.ext rfl h
      have hcz := (hball hb).2
      rw [he] at hcz
      exact hcz.mono inter_subset_right
    · exact ((hball hb).1 h).continuousAt.continuousWithinAt
  have hL : Tendsto (fderiv ℝ f) (𝓝[U] (a : ℂ)) (𝓝 (q • (1 : ℂ →L[ℝ] ℂ))) := by
    apply ((hl.mono_left (nhdsWithin_mono _ inter_subset_right)).smul_const
      (1 : ℂ →L[ℝ] ℂ)).congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    exact (hD z hz).hasDerivAt.complexToReal_fderiv.fderiv.symm
  have hF := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun z hz => (hD z hz).real_of_complex.differentiableWithinAt)
    ((convex_ball _ _).inter (convex_halfSpace_im_gt 0))
    (isOpen_ball.inter (isOpen_lt continuous_const continuous_im)) hC hL
  apply (complex_of_real_derivWithin hF).mono_of_mem_nhdsWithin
  rw [← hH]
  exact mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
    ⟨ball _ r, ball_mem_nhds _ hr, isOpen_ball.inter_closure⟩

private lemma reflect_derivWithin {z : ℂ} {s t : Set ℂ}
    (h : HasDerivWithinAt f q s (conj z)) (hm : MapsTo conj t s) :
    HasDerivWithinAt (fun w => conj (f (conj w))) (conj q) t z := by
  have h₁ := h.complexToReal_fderiv.comp z conjCLE.hasFDerivAt.hasFDerivWithinAt hm
  have h₂ := conjCLE.hasFDerivAt.comp_hasFDerivWithinAt z h₁
  apply complex_of_real_derivWithin
  convert h₂ using 1
  · rfl
  apply ContinuousLinearMap.ext
  intro w
  simp

private lemma derivative_eq_along_real {s : Set ℂ}
    (h : HasDerivWithinAt f q s (a : ℂ))
    (hs : ∀ t : ℝ, (t : ℂ) ∈ s) :
    HasDerivAt (fun t : ℝ => f t) q a := by
  have ht := h.complexToReal_fderiv.comp_hasDerivAt a ofRealCLM.hasDerivAt
    (Eventually.of_forall hs)
  simpa using! ht

/-- Keep the upper half-plane fixed and reflect the values to the lower side. -/
def angularReflection (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if 0 ≤ z.im then f z else conj (f (conj z))

private lemma reflect_deriv_real
    (h : HasDerivWithinAt f q {z | 0 ≤ z.im} (a : ℂ))
    (he : ∀ᶠ t : ℝ in 𝓝 a, conj (f t) = f t) :
    HasDerivAt (angularReflection f) q (a : ℂ) := by
  have h₁ : HasDerivWithinAt (angularReflection f) q {z | 0 ≤ z.im} (a : ℂ) := by
    apply h.congr_of_eventuallyEq _ (by simp [angularReflection])
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact ite_eq_left hw
  have h₂ : HasDerivWithinAt (angularReflection f) (conj q) {z | z.im ≤ 0} (a : ℂ) := by
    have ht : HasDerivWithinAt f q {z | 0 ≤ z.im} (conj (a : ℂ)) := by simpa using h
    have hm : MapsTo conj {z : ℂ | z.im ≤ 0} {z | 0 ≤ z.im} :=
      fun z hz => by simpa using hz
    apply (reflect_derivWithin ht hm).congr_of_eventuallyEq _ (by
      simp [angularReflection, he.self_of_nhds])
    have he' := (continuous_re.continuousAt (x := (a : ℂ))).tendsto.eventually he
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds he'] with w hw hwe
    rcases (show w.im ≤ 0 from hw).eq_or_lt with h0 | h0
    · have hw' : (w.re : ℂ) = w := Complex.ext rfl h0.symm
      rw [hw'] at hwe
      simp [angularReflection,h0,conj_eq_iff_im.mpr h0,hwe]
    · exact ite_eq_right h0.not_ge
  -- Both derivatives restrict to the same real trace. This forces q to be real.
  have hq := (derivative_eq_along_real h₂ (by simp)).unique
    (derivative_eq_along_real h₁ (by simp))
  rw [hq] at h₂
  apply (h₁.union h₂).hasDerivAt
  exact Eventually.of_forall fun z => le_total 0 z.im

/-- The reflected function is analytic at the given real point. There is no
regularity assumption on the family of derivative limits. -/
theorem angularReflection_analyticAt
    (hd : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), DifferentiableAt ℂ f z)
    (hb : ∀ᶠ t : ℝ in 𝓝 a, ContinuousWithinAt f {z | 0 < z.im} (t : ℂ) ∧
      conj (f t) = f t ∧ ∃ q : ℂ, Tendsto (deriv f) (𝓝[{z | 0 < z.im}] (t : ℂ)) (𝓝 q)) :
    AnalyticAt ℂ (angularReflection f) (a : ℂ) := by
  have hd' := eventually_nhdsWithin_iff.mp hd
  have hconj : Tendsto (conj : ℂ → ℂ) (𝓝 (a : ℂ)) (𝓝 (a : ℂ)) := by
    simpa using (continuous_conj.continuousAt (x := (a : ℂ))).tendsto
  have hdiff : ∀ᶠ z in 𝓝 (a : ℂ), DifferentiableAt ℂ (angularReflection f) z := by
    filter_upwards [hd'.eventually_nhds, hconj.eventually hd',
      (continuous_re.continuousAt (x := (a : ℂ))).tendsto.eventually hb.eventually_nhds]
      with z hz hw ht
    rcases lt_trichotomy 0 z.im with h | h | h
    · apply ((hz.self_of_nhds h).hasDerivAt.congr_of_eventuallyEq _).differentiableAt
      filter_upwards [isOpen_lt (continuous_const (y := (0 : ℝ))) continuous_im |>.mem_nhds h] with w hw'
      exact ite_eq_left (le_of_lt hw')
    · have he : (z.re : ℂ) = z := Complex.ext rfl h
      obtain ⟨q,hq⟩ := ht.self_of_nhds.2.2
      rw [← he] at hz ⊢
      have hD := angular_upper_derivWithin (eventually_nhdsWithin_iff.mpr hz)
        (ht.mono fun _ hx => hx.1) hq
      exact (reflect_deriv_real hD (ht.mono fun _ hx => hx.2.1)).differentiableAt
    · have hc := hw (by simpa using h)
      have hf := reflect_derivWithin (z := z)
        (hc.hasDerivAt.hasDerivWithinAt (s := univ)) (mapsTo_univ _ univ)
      apply ((hasDerivWithinAt_univ.mp hf).congr_of_eventuallyEq _).differentiableAt
      filter_upwards [isOpen_lt continuous_im (continuous_const (y := (0 : ℝ))) |>.mem_nhds h] with w hw'
      exact ite_eq_right (not_le.mpr hw')
  exact DifferentiableOn.analyticAt
    (s := {z | DifferentiableAt ℂ (angularReflection f) z})
    (fun z hz => DifferentiableAt.differentiableWithinAt hz) hdiff

/-- Real analyticity of the original parameter recovered as a trace. -/
theorem angular_trace_analyticAt {s : ℝ → ℝ}
    (hd : ∀ᶠ z in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), DifferentiableAt ℂ f z)
    (hb : ∀ᶠ t : ℝ in 𝓝 a, ContinuousWithinAt f {z | 0 < z.im} (t : ℂ) ∧
      f t = ↑(s t) ∧ ∃ q : ℂ, Tendsto (deriv f) (𝓝[{z | 0 < z.im}] (t : ℂ)) (𝓝 q)) :
    AnalyticAt ℝ s a := by
  have ha := angularReflection_analyticAt hd (hb.mono fun t h =>
    ⟨h.1,by rw [h.2.1,conj_ofReal],h.2.2⟩)
  have hr : AnalyticAt ℝ (angularReflection f) (a : ℂ) := ha.restrictScalars
  have htr : AnalyticAt ℝ (fun t : ℝ => (angularReflection f t).re) a :=
    (reCLM.analyticAt _).comp (hr.comp (ofRealCLM.analyticAt a))
  apply htr.congr
  filter_upwards [hb] with t ht
  simp [angularReflection,ht.2.1]

#print axioms angular_upper_derivWithin
#print axioms angularReflection_analyticAt
#print axioms angular_trace_analyticAt
end Wigner.Oval
end
