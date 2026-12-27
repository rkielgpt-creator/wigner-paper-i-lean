module
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Smooth convex approximation of an entire continuous real graph

Convolution with positive normalized compactly supported smooth bump
functions gives a globally C∞ convex graph (respectively concave).
No growth or global integrability assumption on the original graph:
only local integrability is needed. The approximation converges at
each point and uniformly on each compact set.

This is the purely geometric/analytic smoothing step before passing
the actual uniform smooth graph Wigner estimate to continuous graphs.
It does not assert any uniform Wigner operator bound.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open Real Set Filter Topology Metric MeasureTheory ContinuousLinearMap
open scoped Convolution ContDiff Topology

def smoothGraphRadiusDot (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

theorem smoothGraphRadius_pos_dot (n : ℕ) : 0 < smoothGraphRadiusDot n := by
  unfold smoothGraphRadiusDot
  positivity

theorem smoothGraphRadius_tendsto_dot :
    Tendsto smoothGraphRadiusDot atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  exact h.inv_tendsto_atTop

def smoothGraphBumpDot (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨smoothGraphRadiusDot n / 2, smoothGraphRadiusDot n,
    half_pos (smoothGraphRadius_pos_dot n),half_lt_self (smoothGraphRadius_pos_dot n)⟩

def smoothGraphApproxDot (f : ℝ → ℝ) (n : ℕ) : ℝ → ℝ :=
  (smoothGraphBumpDot n).normed (volume : Measure ℝ) ⋆[lsmul ℝ ℝ, volume] f

/-- The literal convolution slice is integrable at every point,
despite arbitrary growth of f at infinity. -/
theorem smoothGraphApprox_integrable_dot {f : ℝ → ℝ} (hf : Continuous f)
    (n : ℕ) (x : ℝ) :
    Integrable (fun t : ℝ => (smoothGraphBumpDot n).normed volume t * f (x-t)) := by
  have hE : ConvolutionExists ((smoothGraphBumpDot n).normed (volume : Measure ℝ))
      f (lsmul ℝ ℝ) volume :=
    (smoothGraphBumpDot n).hasCompactSupport_normed.convolutionExists_left _
      (smoothGraphBumpDot n).continuous_normed hf.locallyIntegrable
  simpa only [ConvolutionExistsAt,lsmul_apply,smul_eq_mul] using hE x

theorem smoothGraphApprox_contDiff_dot {f : ℝ → ℝ} (hf : Continuous f) (n : ℕ) :
    ContDiff ℝ ∞ (smoothGraphApproxDot f n) :=
  (smoothGraphBumpDot n).hasCompactSupport_normed.contDiff_convolution_left _
    (smoothGraphBumpDot n).contDiff_normed hf.locallyIntegrable

/-- Positivity of the mollifier and convexity at the two translated
points prove convexity of the actual convolution under the integral. -/
theorem smoothGraphApprox_convex_dot {f : ℝ → ℝ} (hf : Continuous f)
    (hConv : ConvexOn ℝ univ f) (n : ℕ) :
    ConvexOn ℝ univ (smoothGraphApproxDot f n) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  let φ := (smoothGraphBumpDot n).normed (volume : Measure ℝ)
  have hI (x : ℝ) : Integrable (fun t : ℝ => φ t * f (x-t)) :=
    smoothGraphApprox_integrable_dot hf n x
  simp only [smoothGraphApproxDot,convolution_def,lsmul_apply,smul_eq_mul]
  change (∫ t, φ t*f (a*x+b*y-t)) ≤
    a*(∫ t, φ t*f (x-t))+b*(∫ t, φ t*f (y-t))
  rw [← integral_const_mul a,← integral_const_mul b,
    ← integral_add ((hI x).const_mul a) ((hI y).const_mul b)]
  apply integral_mono (hI (a*x+b*y))
    (((hI x).const_mul a).add ((hI y).const_mul b))
  intro t
  have hcv := hConv.2 (mem_univ (x-t)) (mem_univ (y-t)) ha hb hab
  change f (a*(x-t)+b*(y-t)) ≤ a*f (x-t)+b*f (y-t) at hcv
  have he : a*(x-t)+b*(y-t) = a*x+b*y-t := by
    calc
      _ = a*x+b*y-(a+b)*t := by ring
      _ = _ := by rw [hab,one_mul]
  rw [he] at hcv
  have hφ : 0 ≤ φ t := (smoothGraphBumpDot n).nonneg_normed (μ:=volume) t
  calc
    _ ≤ φ t*(a*f (x-t)+b*f (y-t)) := mul_le_mul_of_nonneg_left hcv hφ
    _ = _ := by
      change φ t*(a*f (x-t)+b*f (y-t)) =
        a*(φ t*f (x-t))+b*(φ t*f (y-t))
      ring

theorem smoothGraphApprox_neg_dot (f : ℝ → ℝ) (n : ℕ) :
    smoothGraphApproxDot (-f) n = -smoothGraphApproxDot f n := by
  funext x
  simp only [smoothGraphApproxDot,convolution_def,Pi.neg_apply,lsmul_apply,smul_neg,integral_neg]

theorem smoothGraphApprox_concave_dot {f : ℝ → ℝ} (hf : Continuous f)
    (hConc : ConcaveOn ℝ univ f) (n : ℕ) :
    ConcaveOn ℝ univ (smoothGraphApproxDot f n) := by
  have hc : ConvexOn ℝ univ (-f) := neg_convexOn_iff.mpr hConc
  have h : ConcaveOn ℝ univ (-smoothGraphApproxDot (-f) n) :=
    neg_concaveOn_iff.mpr (smoothGraphApprox_convex_dot hf.neg hc n)
  rw [smoothGraphApprox_neg_dot,neg_neg] at h
  exact h

theorem smoothGraphApprox_pointwise_dot {f : ℝ → ℝ} (hf : Continuous f)
    (x : ℝ) :
    Tendsto (fun n => smoothGraphApproxDot f n x) atTop (𝓝 (f x)) :=
  ContDiffBump.convolution_tendsto_right_of_continuous
    (μ := (volume : Measure ℝ)) (φ := smoothGraphBumpDot)
    smoothGraphRadius_tendsto_dot hf x

/-- Local uniform convergence, with no global uniform continuity
assumption. The enlarged compact set supplies the finite modulus of
continuity for the positive compactly supported convolution. -/
theorem smoothGraphApprox_uniformOn_compact_dot {f : ℝ → ℝ} (hf : Continuous f)
    {K : Set ℝ} (hK : IsCompact K) :
    TendstoUniformlyOn (smoothGraphApproxDot f) f atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hUC : UniformContinuousOn f (cthickening 1 K) :=
    hK.cthickening.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hUC (ε/2) (half_pos hε)
  have hs : ∀ᶠ n in atTop, smoothGraphRadiusDot n < min 1 δ :=
    smoothGraphRadius_tendsto_dot.eventually_lt_const (lt_min one_pos hδ)
  filter_upwards [hs] with n hn x hx
  have hl (y : ℝ) (hy : y ∈ ball x (smoothGraphRadiusDot n)) :
      dist (f y) (f x) ≤ ε/2 := by
    have hdist : dist y x < smoothGraphRadiusDot n := hy
    have h1 : dist y x ≤ 1 :=
      le_of_lt (hdist.trans (hn.trans_le (min_le_left _ _)))
    have hδ' : dist y x < δ := hdist.trans (hn.trans_le (min_le_right _ _))
    exact (hmod y (mem_cthickening_of_dist_le y x 1 K hx h1)
      x (self_subset_cthickening _ hx) hδ').le
  have h := (smoothGraphBumpDot n).dist_normed_convolution_le
    (μ := (volume : Measure ℝ)) hf.aestronglyMeasurable hl
  rw [dist_comm]
  exact h.trans_lt (half_lt_self hε)

#print axioms smoothGraphRadius_pos_dot
#print axioms smoothGraphRadius_tendsto_dot
#print axioms smoothGraphApprox_integrable_dot
#print axioms smoothGraphApprox_contDiff_dot
#print axioms smoothGraphApprox_convex_dot
#print axioms smoothGraphApprox_neg_dot
#print axioms smoothGraphApprox_concave_dot
#print axioms smoothGraphApprox_pointwise_dot
#print axioms smoothGraphApprox_uniformOn_compact_dot
end Wigner.PaperOneSpectral
