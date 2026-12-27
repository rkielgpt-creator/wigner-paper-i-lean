module
public import PaperOneConvexGraphEnvelope
public import UnboundedStrips
public import UnboundedRepresentative
public import OvalFlatGeometry
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Normed.Module.Convex

@[expose] public section

/-!
# From uniform entire graph bounds to the literal convex region bound

This is only the missing domain reduction after the full-line
convex/concave graph estimate. It does not claim a proof of the
analytic estimate. Entire continuous graph bounds in **both**
orientations are explicit hypotheses. The slab term is handled by
the actual position marginal, not by assuming that truncation of the
midpoint coordinate preserves a graph operator norm.

Compact vertical envelope exhaustion, followed by ordinary compact
balls and the null frontier of a convex set, proves the precise
author QuadraticIntegralBound needed for Theorem 3.1.
-/
noncomputable section
namespace Wigner.PaperOneSpectral
open Real Set Filter Topology Metric MeasureTheory Wigner.Fock Wigner.NegativeCorrection
open scoped SchwartzMap ComplexConjugate

def EntireConvexGraphQuadraticBoundDot (C : ℝ) : Prop :=
  (∀ f : ℝ → ℝ, Continuous f → ConvexOn ℝ univ f →
    ∀ u : 𝓢(ℝ,ℂ), ‖∫ z in {z : ℂ | f z.re ≤ z.im},
      wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C * ‖u.toLp 2 (volume : Measure ℝ)‖^2) ∧
  (∀ f : ℝ → ℝ, Continuous f → ConcaveOn ℝ univ f →
    ∀ u : 𝓢(ℝ,ℂ), ‖∫ z in {z : ℂ | z.im ≤ f z.re},
      wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C * ‖u.toLp 2 (volume : Measure ℝ)‖^2)

/-- The actual strict subgraph paired-diagonal estimate is a common
graph-kernel endpoint. Both curvature orientations are explicit. -/
def EntireGraphSubgraphQuadraticBoundDot (C : ℝ) : Prop :=
  (∀ f : ℝ → ℝ, Continuous f → ConvexOn ℝ univ f →
    ∀ u : 𝓢(ℝ,ℂ), ‖∫ z in {z : ℂ | z.im < f z.re},
      wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C * ‖u.toLp 2 (volume : Measure ℝ)‖^2) ∧
  (∀ f : ℝ → ℝ, Continuous f → ConcaveOn ℝ univ f →
    ∀ u : 𝓢(ℝ,ℂ), ‖∫ z in {z : ℂ | z.im < f z.re},
      wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C * ‖u.toLp 2 (volume : Measure ℝ)‖^2)

/-- Consume the actual strict graph convention, with no strengthened
orientation or unproved graph-boundary premise. -/
theorem entireConvexGraphBound_of_strict_subgraph_dot {C : ℝ}
    (hG : EntireGraphSubgraphQuadraticBoundDot C) :
    EntireConvexGraphQuadraticBoundDot (C+1) := by
  constructor
  · intro f hf hConv u
    let W := wignerLp 1 (u.toLp 2) (u.toLp 2)
    let S : Set ℂ := {z | z.im < f z.re}
    let N := ‖u.toLp 2 (volume : Measure ℝ)‖^2
    have hW : Integrable W := plane_wigner_integrable one_pos u u
    have hS : MeasurableSet S :=
      measurableSet_lt Complex.continuous_im.measurable
        (hf.measurable.comp Complex.continuous_re.measurable)
    have he : Sᶜ = {z : ℂ | f z.re ≤ z.im} := by
      ext z
      simp [S,not_lt]
    have hTotal : ‖∫ z,W z‖ ≤ N := by
      rw [Wigner.Oval.wignerLp_total one_pos hW]
      simpa only [N,pow_two] using
        norm_inner_le_norm (𝕜 := ℂ) (u.toLp 2 (volume : Measure ℝ)) (u.toLp 2 volume)
    change ‖∫ z in {z : ℂ | f z.re ≤ z.im}, W z‖ ≤ (C+1)*N
    rw [← he,setIntegral_compl hS hW]
    calc
      _ ≤ ‖∫ z,W z‖+‖∫ z in S,W z‖ := norm_sub_le _ _
      _ ≤ N+C*N := add_le_add hTotal (hG.1 f hf hConv u)
      _ = _ := by ring
  · intro f hf hConv u
    have he : ({z : ℂ | z.im ≤ f z.re}:Set ℂ) =ᵐ[volume]
        {z : ℂ | z.im < f z.re} := by
      filter_upwards [Wigner.Oval.ae_off_graph hf.measurable] with z hz
      exact ⟨fun h => lt_of_le_of_ne h hz,le_of_lt⟩
    rw [Measure.restrict_congr_set he]
    exact (hG.2 f hf hConv u).trans (mul_le_mul_of_nonneg_right
      (by linarith : C ≤ C+1) (sq_nonneg _))

/-- The full projection slab has absolute diagonal bound one. The
already proved position marginal and nonnegative density suffice. -/
theorem strip_mass_abs_le_dot {D : Set ℝ} (hD : MeasurableSet D)
    (u : 𝓢(ℝ,ℂ)) :
    ‖∫ z in {z : ℂ | z.re ∈ D}, wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
      ‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  have he : (∫ q in D, u q * conj (u q)) =
      ↑((∫ q in D, Complex.normSq (u q)) : ℝ) := by
    simp_rw [Complex.mul_conj]; exact integral_complex_ofReal
  have hp : 0 ≤ ∫ q in D, Complex.normSq (u q) :=
    integral_nonneg fun q => Complex.normSq_nonneg _
  have h := strip_mass_le hD one_pos u
  rw [strip_marginal hD one_pos u u,he,Complex.ofReal_re] at h
  rw [strip_marginal hD one_pos u u,he,Complex.norm_of_nonneg hp]
  exact h

/-- The bounded epigraph approximation has the same bound at the
vertical upward closure by dominated (antitone set) convergence. -/
theorem upperVerticalClosure_bound_dot {C : ℝ}
    (hG : EntireConvexGraphQuadraticBoundDot C) {K : Set ℂ}
    (hK : IsCompact K) (hN : K.Nonempty) (hConv : Convex ℝ K)
    (u : 𝓢(ℝ,ℂ)) :
    ‖∫ z in upperVerticalClosureDot K,
      wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C * ‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  let W := wignerLp 1 (u.toLp 2) (u.toLp 2)
  have hW : Integrable W := plane_wigner_integrable one_pos u u
  have ht := tendsto_setIntegral_of_antitone (f := W)
    (s := lowerEnvelopeRegionDot K)
    (fun n => (lowerEnvelopeRegion_closed hK hN hConv n).measurableSet)
    (lowerEnvelopeRegion_antitone hK hN) ⟨0,hW.integrableOn⟩
  rw [lowerEnvelope_intersection hK hN] at ht
  exact le_of_tendsto' ht.norm (fun n => hG.1 (lowerEnvelopeDot K n)
    (lowerEnvelope_continuous hK hN hConv n)
    (lowerEnvelope_convex hK hN hConv n) u)

/-- The downward closure uses the opposite (concave hypograph)
bound, rather than assuming an orientation without proof. -/
theorem lowerVerticalClosure_bound_dot {C : ℝ}
    (hG : EntireConvexGraphQuadraticBoundDot C) {K : Set ℂ}
    (hK : IsCompact K) (hN : K.Nonempty) (hConv : Convex ℝ K)
    (u : 𝓢(ℝ,ℂ)) :
    ‖∫ z in lowerVerticalClosureDot K,
      wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
        C * ‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  let W := wignerLp 1 (u.toLp 2) (u.toLp 2)
  have hW : Integrable W := plane_wigner_integrable one_pos u u
  have ht := tendsto_setIntegral_of_antitone (f := W)
    (s := upperEnvelopeRegionDot K)
    (fun n => (upperEnvelopeRegion_closed hK hN hConv n).measurableSet)
    (upperEnvelopeRegion_antitone hK hN) ⟨0,hW.integrableOn⟩
  rw [upperEnvelope_intersection hK hN] at ht
  exact le_of_tendsto' ht.norm (fun n => hG.2 (upperEnvelopeDot K n)
    (upperEnvelope_continuous hK hN hConv n)
    (upperEnvelope_concave hK hN hConv n) u)

/-- Exact identity for the compact convex region and the full
projection slab, proved pointwise on indicators before integration. -/
theorem compactConvex_pairing_identity_dot {K : Set ℂ}
    (hK : IsCompact K) (hN : K.Nonempty) (hConv : Convex ℝ K)
    (F : ℂ → ℂ) (hF : Integrable F) :
    (∫ z in K, F z)+(∫ z in {z : ℂ | z.re ∈ Complex.re '' K}, F z) =
      (∫ z in upperVerticalClosureDot K, F z)+
      (∫ z in lowerVerticalClosureDot K, F z) := by
  have hD : MeasurableSet (Complex.re '' K) :=
    (hK.image Complex.continuous_re).measurableSet
  have hS : MeasurableSet {z : ℂ | z.re ∈ Complex.re '' K} :=
    hD.preimage Complex.continuous_re.measurable
  have hL : MeasurableSet (upperVerticalClosureDot K) := by
    rw [← lowerEnvelope_intersection hK hN]
    exact MeasurableSet.iInter
      (fun n => (lowerEnvelopeRegion_closed hK hN hConv n).measurableSet)
  have hU : MeasurableSet (lowerVerticalClosureDot K) := by
    rw [← upperEnvelope_intersection hK hN]
    exact MeasurableSet.iInter
      (fun n => (upperEnvelopeRegion_closed hK hN hConv n).measurableSet)
  rw [← integral_indicator hK.measurableSet,← integral_indicator hS,
      ← integral_indicator hL,← integral_indicator hU,
      ← integral_add (hF.indicator hK.measurableSet) (hF.indicator hS),
      ← integral_add (hF.indicator hL) (hF.indicator hU)]
  apply integral_congr_ae
  filter_upwards with z
  change K.indicator F z + ({z : ℂ | z.re ∈ Complex.re '' K}:Set ℂ).indicator F z =
    (upperVerticalClosureDot K).indicator F z+(lowerVerticalClosureDot K).indicator F z
  have hi := congrArg (fun S : Set ℂ => S.indicator F z)
    (verticalClosures_intersection hConv).symm
  have hu := congrArg (fun S : Set ℂ => S.indicator F z)
    (verticalClosures_union K).symm
  rw [hi,hu]
  by_cases hLz : z ∈ upperVerticalClosureDot K <;>
    by_cases hUz : z ∈ lowerVerticalClosureDot K <;>
    simp [Set.indicator,hLz,hUz]

/-- Uniform bound for every compact convex K, including empty or
lower-dimensional regions. No positive interior assumption. -/
theorem compactConvex_quadratic_bound_dot {C : ℝ} (hC : 0 ≤ C)
    (hG : EntireConvexGraphQuadraticBoundDot C) {K : Set ℂ}
    (hK : IsCompact K) (hConv : Convex ℝ K) (u : 𝓢(ℝ,ℂ)) :
    ‖∫ z in K, wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
      (2*C+1)*‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  by_cases hN : K.Nonempty
  · let W := wignerLp 1 (u.toLp 2) (u.toLp 2)
    have hW : Integrable W := plane_wigner_integrable one_pos u u
    let D := Complex.re '' K
    let N := ‖u.toLp 2 (volume : Measure ℝ)‖^2
    let L := ∫ z in upperVerticalClosureDot K,W z
    let U := ∫ z in lowerVerticalClosureDot K,W z
    let S := ∫ z in {z : ℂ | z.re ∈ D},W z
    have hD : MeasurableSet D := (hK.image Complex.continuous_re).measurableSet
    have hL : ‖L‖ ≤ C*N := upperVerticalClosure_bound_dot hG hK hN hConv u
    have hU : ‖U‖ ≤ C*N := lowerVerticalClosure_bound_dot hG hK hN hConv u
    have hS : ‖S‖ ≤ N := strip_mass_abs_le_dot hD u
    have hId : (∫ z in K,W z)+S = L+U :=
      compactConvex_pairing_identity_dot hK hN hConv W hW
    have hEq : (∫ z in K,W z) = L+U-S := eq_sub_of_add_eq hId
    change ‖∫ z in K,W z‖ ≤ (2*C+1)*N
    rw [hEq]
    calc
      _ ≤ ‖L+U‖+‖S‖ := norm_sub_le _ _
      _ ≤ ‖L‖+‖U‖+‖S‖ := by linarith [norm_add_le L U]
      _ ≤ C*N+C*N+N := add_le_add (add_le_add hL hU) hS
      _ = _ := by ring
  · rw [Set.not_nonempty_iff_eq_empty.mp hN,setIntegral_empty,norm_zero]
    exact mul_nonneg (by linarith) (sq_nonneg _)

/-- Closed convex sets need not be bounded: compact ball exhaustion
uses the genuine integrability of the physical Schwartz Wigner
function, not an assumption about arbitrary L² Wigner integrals. -/
theorem closedConvex_quadratic_bound_dot {C : ℝ} (hC : 0 ≤ C)
    (hG : EntireConvexGraphQuadraticBoundDot C) {K : Set ℂ}
    (hK : IsClosed K) (hConv : Convex ℝ K) (u : 𝓢(ℝ,ℂ)) :
    ‖∫ z in K, wignerLp 1 (u.toLp 2) (u.toLp 2) z‖ ≤
      (2*C+1)*‖u.toLp 2 (volume : Measure ℝ)‖^2 := by
  let B (n : ℕ) := K ∩ Metric.closedBall (0:ℂ) (n:ℝ)
  let W := wignerLp 1 (u.toLp 2) (u.toLp 2)
  have hW : Integrable W := plane_wigner_integrable one_pos u u
  have hb (n : ℕ) : IsCompact (B n) :=
    (isCompact_closedBall (0:ℂ) (n:ℝ)).inter_left hK
  have hc (n : ℕ) : Convex ℝ (B n) := hConv.inter (convex_closedBall _ _)
  have hm : Monotone B := by
    intro n m hnm
    exact inter_subset_inter_right K
      (Metric.closedBall_subset_closedBall (by exact_mod_cast hnm))
  have hUnion : (⋃ n : ℕ, B n) = K := by
    ext z
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact hn.1
    · intro hz
      obtain ⟨n,hn⟩ := exists_nat_ge ‖z‖
      apply mem_iUnion.mpr
      exact ⟨n,hz,by simpa [Metric.mem_closedBall,dist_zero_right] using hn⟩
  have ht := tendsto_setIntegral_of_monotone (f := W) (s := B)
    (fun n => (hb n).measurableSet) hm hW.integrableOn
  rw [hUnion] at ht
  exact le_of_tendsto' ht.norm
    (fun n => compactConvex_quadratic_bound_dot hC hG (hb n) (hc n) u)

/-- All convex boundary conventions are covered, including non-Borel
subsets of a null frontier. Lower-dimensional convex regions have
zero Wigner pairing because their closures are null. -/
theorem convex_emptyInterior_pairing_zero_dot {K : Set ℂ}
    (hConv : Convex ℝ K) (hEmpty : interior K = ∅)
    (u v : 𝓢(ℝ,ℂ)) :
    (∫ z in K, wignerLp 1 (u.toLp 2) (v.toLp 2) z) = 0 := by
  have h0 := hConv.addHaar_frontier (volume : Measure ℂ)
  rw [frontier,hEmpty,diff_empty] at h0
  have hK0 : (volume : Measure ℂ) K = 0 := measure_mono_null subset_closure h0
  rw [Measure.restrict_eq_zero.mpr hK0,integral_zero_measure]

/-- The exact current author's predicate, with no change to its
definition, is obtained for every convex region from the uniform
whole-line graph estimate and standard Wigner marginal/integrability. -/
theorem convex_quadraticIntegralBound_of_graph_bound_dot {C : ℝ}
    (hC : 0 ≤ C) (hG : EntireConvexGraphQuadraticBoundDot C)
    {K : Set ℂ} (hConv : Convex ℝ K) : QuadraticIntegralBound K := by
  refine ⟨2*C+1,by linarith,?_⟩
  intro u
  have he : closure K =ᵐ[volume] K :=
    closure_ae_eq_of_null_frontier (hConv.addHaar_frontier volume)
  rw [← Measure.restrict_congr_set he]
  exact closedConvex_quadratic_bound_dot hC hG isClosed_closure hConv.closure u

#print axioms entireConvexGraphBound_of_strict_subgraph_dot
#print axioms strip_mass_abs_le_dot
#print axioms upperVerticalClosure_bound_dot
#print axioms lowerVerticalClosure_bound_dot
#print axioms compactConvex_pairing_identity_dot
#print axioms compactConvex_quadratic_bound_dot
#print axioms closedConvex_quadratic_bound_dot
#print axioms convex_emptyInterior_pairing_zero_dot
#print axioms convex_quadraticIntegralBound_of_graph_bound_dot
end Wigner.PaperOneSpectral
