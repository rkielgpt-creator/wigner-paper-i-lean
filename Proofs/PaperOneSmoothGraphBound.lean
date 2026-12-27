module
public import PaperOneSmoothConvexGraph
public import PaperOneConvexGraphBound
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Passage from smooth entire graph bounds to the actual region bound

Only the analytic estimate for all smooth convex/concave entire graphs
is a hypothesis. The regularity passage does not change its constant,
does not strengthen either curvature orientation, and does not assume
already-bounded graph or localization operators.

The integrals below are the literal diagonal Schwartz Wigner
integrals from the author's QuadraticIntegralBound. Off the null
graph, convergence of graph heights implies eventual equality of
the indicator functions. The integrable dominating function is the
actual absolute Schwartz Wigner function.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open Real Set Filter Topology MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped SchwartzMap ContDiff ComplexConjugate

theorem strictSubgraphWigner_pairing_tendsto_dot
    {f : ℝ → ℝ} (hf : Continuous f) {g : ℕ → ℝ → ℝ}
    (hg : ∀ n, Continuous (g n))
    (hpoint : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (u : 𝓢(ℝ,ℂ)) :
    Tendsto (fun n => ∫ z in {z : ℂ | z.im < g n z.re},
      wignerLp 1 (u.toLp 2) (u.toLp 2) z) atTop
      (𝓝 (∫ z in {z : ℂ | z.im < f z.re},
        wignerLp 1 (u.toLp 2) (u.toLp 2) z)) := by
  let W := wignerLp 1 (u.toLp 2) (u.toLp 2)
  let S (n : ℕ) : Set ℂ := {z | z.im < g n z.re}
  let T : Set ℂ := {z | z.im < f z.re}
  have hW : Integrable W := plane_wigner_integrable one_pos u u
  have hSm (n : ℕ) : MeasurableSet (S n) :=
    measurableSet_lt Complex.continuous_im.measurable
      ((hg n).measurable.comp Complex.continuous_re.measurable)
  have hTm : MeasurableSet T :=
    measurableSet_lt Complex.continuous_im.measurable
      (hf.measurable.comp Complex.continuous_re.measurable)
  have hi : Tendsto (fun n => ∫ z, (S n).indicator W z) atTop
      (𝓝 (∫ z,T.indicator W z)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun z => ‖W z‖)
    · exact Eventually.of_forall fun n => hW.aestronglyMeasurable.indicator (hSm n)
    · exact Eventually.of_forall fun _ => ae_of_all _ fun z => norm_indicator_le_norm_self W z
    · exact hW.norm
    · filter_upwards [Wigner.Oval.ae_off_graph hf.measurable] with z hz
      by_cases h : z.im < f z.re
      · have he : ∀ᶠ n in atTop, z.im < g n z.re :=
          (hpoint z.re).eventually_const_lt h
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn
        simp [S,T,h,hn]
      · have h' : f z.re < z.im := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hz)
        have he : ∀ᶠ n in atTop, g n z.re < z.im :=
          (hpoint z.re).eventually_lt_const h'
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with n hn
        simp [S,T,h,not_lt.mpr hn.le]
  have he (n : ℕ) : (∫ z, (S n).indicator W z) = ∫ z in S n,W z :=
    integral_indicator (hSm n)
  have he0 : (∫ z,T.indicator W z) = ∫ z in T,W z :=
    integral_indicator hTm
  simpa only [he,he0] using hi

/-- The exact smooth entire graph estimate still to be supplied by the
physical truncated graph operator estimate. The regularity 2 is the
manuscript's sufficient differentiability for the curvature analysis. -/
def C2EntireGraphSubgraphQuadraticBoundDot (C : ℝ) : Prop :=
  (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ConvexOn ℝ univ f →
    ∀ u : 𝓢(ℝ,ℂ), ‖∫ z in {z : ℂ | z.im < f z.re},
      wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C * ‖u.toLp 2 (volume : Measure ℝ)‖^2) ∧
  (∀ f : ℝ → ℝ, ContDiff ℝ 2 f → ConcaveOn ℝ univ f →
    ∀ u : 𝓢(ℝ,ℂ), ‖∫ z in {z : ℂ | z.im < f z.re},
      wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C * ‖u.toLp 2 (volume : Measure ℝ)‖^2)

theorem entireGraphSubgraphBound_of_C2_dot {C : ℝ}
    (hSmooth : C2EntireGraphSubgraphQuadraticBoundDot C) :
    EntireGraphSubgraphQuadraticBoundDot C := by
  constructor
  · intro f hf hConv u
    let g := smoothGraphApproxDot f
    have hgn (n : ℕ) : ContDiff ℝ 2 (g n) :=
      (smoothGraphApprox_contDiff_dot hf n).of_le (by simp)
    have hlim := strictSubgraphWigner_pairing_tendsto_dot hf
      (fun n => (hgn n).continuous) (smoothGraphApprox_pointwise_dot hf) u
    exact le_of_tendsto' hlim.norm fun n =>
      hSmooth.1 (g n) (hgn n) (smoothGraphApprox_convex_dot hf hConv n) u
  · intro f hf hConc u
    let g := smoothGraphApproxDot f
    have hgn (n : ℕ) : ContDiff ℝ 2 (g n) :=
      (smoothGraphApprox_contDiff_dot hf n).of_le (by simp)
    have hlim := strictSubgraphWigner_pairing_tendsto_dot hf
      (fun n => (hgn n).continuous) (smoothGraphApprox_pointwise_dot hf) u
    exact le_of_tendsto' hlim.norm fun n =>
      hSmooth.2 (g n) (hgn n) (smoothGraphApprox_concave_dot hf hConc n) u

/-- Composition with the compact vertical-envelope reduction.
The only non-geometric premise is the uniform smooth entire
graph estimate at the same original constant C. -/
theorem convex_quadraticIntegralBound_of_C2_graph_dot {C : ℝ} (hC : 0 ≤ C)
    (hSmooth : C2EntireGraphSubgraphQuadraticBoundDot C)
    {K : Set ℂ} (hK : Convex ℝ K) : QuadraticIntegralBound K :=
  convex_quadraticIntegralBound_of_graph_bound_dot (by linarith : 0 ≤ C+1)
    (entireConvexGraphBound_of_strict_subgraph_dot
      (entireGraphSubgraphBound_of_C2_dot hSmooth)) hK

#print axioms strictSubgraphWigner_pairing_tendsto_dot
#print axioms entireGraphSubgraphBound_of_C2_dot
#print axioms convex_quadraticIntegralBound_of_C2_graph_dot
end Wigner.PaperOneSpectral
