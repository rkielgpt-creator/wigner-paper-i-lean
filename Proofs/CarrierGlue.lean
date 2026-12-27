module
public import CarrierLocal
public import Mathlib.Analysis.Analytic.IsolatedZeros

@[expose] public section

/-!
# Entire extension from scaled Gaussian estimates

Paper I, final step of Lemma 3.4. The radius in the local continuation
lemma is independent of the scale. After rescaling, the branches agree
on intersections by the identity principle.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Set Filter Topology Metric

def scaledHeight (f : ℝ → ℝ) (a : ℝ) : ℝ → ℂ :=
  (Icc (-3 : ℝ) 3).indicator (fun y => (f (a*y) : ℂ))

private theorem scaledHeight_eq {f : ℝ → ℝ} (a : ℝ) {x : ℝ} (hx : |x| < 3) :
    scaledHeight f a x = (f (a*x) : ℂ) :=
  indicator_of_mem (Ioo_subset_Icc_self (abs_lt.mp hx)) _

private theorem scaledHeight_data {f : ℝ → ℝ} (hf : Continuous f) (a : ℝ) :
    Measurable (scaledHeight f a) ∧ HasCompactSupport (scaledHeight f a) ∧
    (∃ B : ℝ, ∀ y, ‖scaledHeight f a y‖ ≤ B) ∧
    (∀ x : ℝ, |x-0| < 2 →
      (scaledHeight f a x).im = 0 ∧ ContinuousAt (scaledHeight f a) x) := by
  let g (y : ℝ) := (f (a*y) : ℂ)
  have hg : Continuous g := by unfold g; fun_prop
  have hK : IsCompact (Icc (-3 : ℝ) 3) := isCompact_Icc
  refine ⟨hg.measurable.indicator measurableSet_Icc, ?_, ?_, ?_⟩
  · apply HasCompactSupport.intro' hK isClosed_Icc
    exact fun y hy => indicator_of_notMem hy _
  · obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
    refine ⟨max B 0, fun y => ?_⟩
    by_cases hy : y ∈ Icc (-3 : ℝ) 3
    · rw [scaledHeight, indicator_of_mem hy]
      exact (hB y hy).trans (le_max_left _ _)
    · rw [scaledHeight, indicator_of_notMem hy, norm_zero]
      exact le_max_right _ _
  · intro x hx
    rw [sub_zero] at hx
    have h : |x| < 3 := by linarith
    refine ⟨by rw [scaledHeight_eq _ h, Complex.ofReal_im], hg.continuousAt.congr ?_⟩
    filter_upwards [continuous_abs.continuousAt.tendsto.eventually_lt_const h] with y hy
    exact (scaledHeight_eq a hy).symm

private theorem entire_of_disk_extensions {f : ℝ → ℝ}
    (hall : ∀ R : ℝ, ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball 0 R) ∧
      ∀ t : ℝ, |t| < R → H t = (f t : ℂ)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F t = (f t : ℂ) := by
  choose H hH ht using hall
  have agree {r s : ℝ} {z : ℂ} (hr : ‖z‖ < r) (hs : ‖z‖ < s) : H r z = H s z := by
    let m := min r s
    have hm : 0 < m := (norm_nonneg _).trans_lt (lt_min hr hs)
    have hr' := (hH r).mono (ball_subset_ball (min_le_left r s))
    have hs' := (hH s).mono (ball_subset_ball (min_le_right r s))
    refine (hr'.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
      (hs'.analyticOnNhd isOpen_ball) (convex_ball (0:ℂ) m).isPreconnected
      (mem_ball_self hm) ?_ (mem_ball_zero_iff.mpr (lt_min hr hs))
    have hT : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (0:ℂ)) := by
      have he : Tendsto Complex.ofReal (𝓝[≠] (0:ℝ)) (𝓝[≠] (↑(0:ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
          (fun _ hx => mt Complex.ofReal_inj.mp hx)
      simpa only [Complex.ofReal_zero] using he
    apply hT.frequently
    apply Eventually.frequently
    filter_upwards [(continuous_abs.continuousAt.tendsto.eventually_lt_const
      (show |(0:ℝ)| < m by simpa using hm)).filter_mono nhdsWithin_le_nhds] with t h
    exact (ht r t (lt_min_iff.mp h).1).trans (ht s t (lt_min_iff.mp h).2).symm
  let F (z : ℂ) := H (‖z‖+1) z
  refine ⟨F, fun z => ?_, fun t => ht _ _ ?_⟩
  · let r := ‖z‖+1
    have hz : z ∈ ball (0:ℂ) r := mem_ball_zero_iff.mpr (lt_add_one _)
    refine ((hH r).differentiableAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    exact agree (lt_add_one _) (mem_ball_zero_iff.mp hw)
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact lt_add_one _

/-- Eventual Gaussian decay at every sufficiently large real scale gives
one entire function whose restriction is the original height. -/
theorem entire_of_scaled_decay {f : ℝ → ℝ} (hf : Continuous f)
    (hdec : ∃ c : ℝ, 0 < c ∧ ∀ᶠ a : ℝ in atTop, ∀ᶠ L : ℝ in atTop,
      ∀ x : ℝ, |x| ≤ 2 → ‖gaussianH (scaledHeight f a) L x‖ ≤ Real.exp (-c*L)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ t : ℝ, F t = (f t : ℂ) := by
  obtain ⟨c,hc,hscale⟩ := hdec
  obtain ⟨ρ,hρ,hρ',hlocal⟩ := gaussian_local_continuation (r := 2) (by norm_num) hc
  apply entire_of_disk_extensions
  intro R
  obtain ⟨a,ha,hR,hdec⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_gt_atTop (R/ρ)).and hscale)).exists
  have hlarge : R < ρ * a := by rw [mul_comm]; exact (div_lt_iff₀ hρ).mp hR
  obtain ⟨hm,hs,⟨B,hB⟩,hreal⟩ := scaledHeight_data hf a
  have hbound : ∀ᶠ L : ℝ in atTop, ∀ x : ℝ, |x-0| ≤ 2 →
      ‖gaussianH (scaledHeight f a) L x‖ ≤ 1 * Real.exp (-c*L) := by
    simpa only [sub_zero, one_mul] using hdec
  obtain ⟨H,hd,ht⟩ := (hlocal hm hB hs hbound).1 hreal
  rw [Complex.ofReal_zero] at hd
  refine ⟨fun z => H (z / (a : ℂ)), ?_, ?_⟩
  · intro z hz
    have he : z / (a : ℂ) ∈ ball (0:ℂ) ρ := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos ha, div_lt_iff₀ ha]
      exact (mem_ball_zero_iff.mp hz).trans hlarge
    exact ((hd.differentiableAt (isOpen_ball.mem_nhds he)).comp z
      (differentiableAt_id.div_const (a : ℂ))).differentiableWithinAt
  · intro t htr
    have hy : |t/a| < ρ := by
      rw [abs_div, abs_of_pos ha, div_lt_iff₀ ha]
      exact htr.trans hlarge
    have hy' : |t/a| < 3 := hy.trans ((lt_min_iff.mp hρ').1.trans (by norm_num))
    change H ((t:ℂ) / (a:ℂ)) = _
    rw [← Complex.ofReal_div, ht (t/a) (by simpa using hy), scaledHeight_eq a hy',
      mul_div_cancel₀ _ ha.ne']

#print axioms entire_of_scaled_decay
end Wigner.NegativeCorrection
