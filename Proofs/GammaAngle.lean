module
public import MeasurableChord

@[expose] public section

/-! A bounded measurable angular density pairs integrably with the rotated
physical product. The Radon representative gives joint measurability before
the line integral, with a uniform bound on its absolute integral. -/
noncomputable section
namespace Wigner.Strip.Interior
open Wigner.Fock Real MeasureTheory Filter Set Topology
open scoped SchwartzMap

theorem bounded_angle {b : ℝ × ℝ → ℂ} (hb : Measurable b) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ p, ‖b p‖ ≤ M) {h : ℝ} (hh : 0 < h) (f k : 𝓢(ℝ, ℂ)) :
    (∀ t : ℝ, Integrable (fun x : ℝ => b (t,x) * rotatedProduct hh t f k x)) ∧
    IntegrableOn (fun t => ∫ x : ℝ, b (t,x) * rotatedProduct hh t f k x)
      (Ioo (-π) π) volume := by
  obtain ⟨A, _, _, hP⟩ := wigner_slice_family hh f k
  let P := radonSlice (wignerLp h (f.toLp 2) (k.toLp 2))
  let G (t x : ℝ) := b (t,x) * P t x
  have hm : StronglyMeasurable (fun p : ℝ × ℝ => G p.1 p.2) :=
    hb.stronglyMeasurable.mul
      (measurable_radon_joint (wignerLp_continuous hh _ _).stronglyMeasurable)
  have he (t : ℝ) : G t =ᵐ[volume] fun x => b (t,x) * rotatedProduct hh t f k x := by
    have ht : P t =ᵐ[volume] rotatedProduct hh t f k := rotated_marginal hh t f k
    filter_upwards [ht] with x hx
    exact congrArg (fun z => b (t,x) * z) hx
  have hle (t x : ℝ) : ‖G t x‖ ≤ M * ‖P t x‖ := by
    unfold G
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _)
  constructor
  · intro t
    have ht : Measurable (fun x : ℝ => (t,x)) := measurable_const.prodMk measurable_id
    have hbt : Measurable (fun x => b (t,x)) := hb.comp ht
    have hpt : Integrable (P t) := (hP t).1
    have hi : Integrable (G t) := (hpt.norm.const_mul M).mono'
      (hbt.aestronglyMeasurable.mul hpt.aestronglyMeasurable)
      (Eventually.of_forall (hle t))
    exact hi.congr (he t)
  · have hmeas : StronglyMeasurable (fun t => ∫ x, G t x) :=
      StronglyMeasurable.integral_prod_right (f := G) hm
    have heq (t : ℝ) : (∫ x, b (t,x) * rotatedProduct hh t f k x) = ∫ x, G t x :=
      integral_congr_ae (he t).symm
    simp_rw [heq]
    let μ := volume.restrict (Ioo (-π) π)
    have hi : Integrable (fun _ : ℝ => M * A) μ := integrableOn_const
    refine hi.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    refine (norm_integral_le_of_norm_le ((hP t).1.norm.const_mul M)
      (Eventually.of_forall (hle t))).trans ?_
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hP t).2.1 hM

#print axioms bounded_angle
end Wigner.Strip.Interior
