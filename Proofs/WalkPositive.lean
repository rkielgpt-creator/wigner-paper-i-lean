module
public import WalkMean
public import WalkScale

@[expose] public section

/-!
# Positive averages over scales and centers

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's proof in `walk.tex` (5460dd1c, lines 116-119).
-/

noncomputable section
namespace Wigner.Walk
open MeasureTheory Real Set Filter Topology

/-- Only positive scales matter to the joint law. -/
theorem scalePoint_ae_pos (K : Set ℂ) :
    ∀ᵐ p ∂scaleLaw.prod (uniformPoint K), 0 < p.1 := by
  have ht : ∀ᵐ t ∂scaleLaw, t ∈ Ioi (0 : ℝ) :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)
  exact Measure.quasiMeasurePreserving_fst.ae ht

/-- No continuity or measurability at nonpositive scales is needed. -/
theorem scalePoint_integrable {K : Set ℂ} (hK : volume K = ENNReal.ofReal π)
    {F : ℝ × ℂ → ℝ} (hc : ContinuousOn F (Ioi (0 : ℝ) ×ˢ univ))
    (hb : ∀ p, F p ∈ Icc 0 1) : Integrable F (scaleLaw.prod (uniformPoint K)) := by
  let _ := uniformPoint_prob hK
  have hm : ∀ᵐ p ∂scaleLaw.prod (uniformPoint K), p ∈ Ioi (0 : ℝ) ×ˢ univ := by
    filter_upwards [scalePoint_ae_pos K] with p hp
    exact ⟨hp, mem_univ _⟩
  apply Integrable.of_bound _ 1
  · exact ae_of_all _ fun p => by rw [Real.norm_of_nonneg (hb p).1]; exact (hb p).2
  · rw [← Measure.restrict_eq_self_of_ae_mem hm]
    exact hc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)

/-- The joint average equals the scale integral of the uniform center average. -/
theorem scalePoint_integral_eq {K : Set ℂ} (hK : volume K = ENNReal.ofReal π)
    {F : ℝ × ℂ → ℝ} (hc : ContinuousOn F (Ioi (0 : ℝ) ×ˢ univ))
    (hb : ∀ p, F p ∈ Icc 0 1) :
    (∫ p, F p ∂scaleLaw.prod (uniformPoint K)) =
      ∫ t, ∫ z, F (t,z) ∂uniformPoint K ∂scaleLaw := by
  let _ := uniformPoint_prob hK
  exact integral_prod F (scalePoint_integrable hK hc hb)

/-- Every neighborhood of a positive scale has positive exponential mass. -/
private lemma scaleLaw_pos_nhds {t : ℝ} (ht : 0 < t) {U : Set ℝ} (hU : U ∈ 𝓝 t) :
    0 < scaleLaw U := by
  have hac : volume.restrict (Ioi (0 : ℝ)) ≪ scaleLaw :=
    withDensity_absolutelyContinuous' (by fun_prop)
      (ae_of_all _ fun s => (ENNReal.ofReal_pos.mpr (Real.exp_pos (-s))).ne')
  apply hac.pos_mono
  rw [Measure.restrict_apply' measurableSet_Ioi]
  exact volume.measure_pos_of_mem_nhds (inter_mem hU (Ioi_mem_nhds ht))

/-- A positive value at an interior center and positive scale gives a
rectangle of positive probability in the support of the integrand. -/
theorem scalePoint_integral_pos {K : Set ℂ} (hk : IsCompact K)
    (hK : volume K = ENNReal.ofReal π) {F : ℝ × ℂ → ℝ}
    (hc : ContinuousOn F (Ioi (0 : ℝ) ×ˢ univ)) (hb : ∀ p, F p ∈ Icc 0 1)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ interior K) (hp : 0 < F (t,z)) :
    0 < ∫ p, F p ∂scaleLaw.prod (uniformPoint K) := by
  let _ := uniformPoint_prob hK
  apply (integral_pos_iff_support_of_nonneg (fun p => (hb p).1)
    (scalePoint_integrable hK hc hb)).2
  have hat : ContinuousAt F (t,z) :=
    (hc (t,z) ⟨ht, mem_univ _⟩).continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)
  have hs : Function.support F ∈ 𝓝 (t,z) := hat.eventually_ne hp.ne'
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hs
  refine lt_of_lt_of_le ?_ (measure_mono hUV)
  rw [Measure.prod_prod]
  apply ENNReal.mul_pos (scaleLaw_pos_nhds ht hU).ne'
  rw [uniformPoint, smul_apply, smul_eq_mul, Measure.restrict_apply' hk.measurableSet]
  exact (ENNReal.mul_pos (by positivity)
    (volume.measure_pos_of_mem_nhds (inter_mem hV (mem_interior_iff_mem_nhds.mp hz))).ne').ne'

#print axioms scalePoint_ae_pos
#print axioms scalePoint_integrable
#print axioms scalePoint_integral_eq
#print axioms scalePoint_integral_pos
end Wigner.Walk
