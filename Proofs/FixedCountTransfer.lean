module
public import FixedCountPackets

@[expose] public section

/-! # Hilbert-space transference and the flat-block estimate

The bound is valid for every integrable kernel, including compactly
supported kernels. The proof applies Plancherel to rescaled packets and
passes to the limit by dominated convergence.
-/
noncomputable section
namespace Flandrin.FixedCount
open MeasureTheory Filter Topology FourierTransform
open scoped ComplexInnerProductSpace Matrix

namespace Transfer
variable {ι H : Type*} [Fintype ι]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (V : (ι → ℝ) → H ≃ₗᵢ[ℂ] H) (hV : ∀ u, Continuous (fun t => V t u))
  (hA : ∀ t s u, V (t+s) u = V t (V s u))

include hV hA in
theorem pairing_bound {h : (ι → ℝ) → ℂ} (hh : Integrable h volume)
    {B : ℝ} (hb : FourierBound h B) (v u : H) :
    ‖∫ t, h t * ⟪v,V t u⟫‖ ≤ B * (‖v‖ * ‖u‖) := by
  obtain ⟨χ,hc⟩ := exists_test ι
  have lim : Tendsto (fun r => ∫ t, h t * (corr χ r t * ⟪v,V t u⟫)) (𝓝[≠] (0:ℝ))
      (𝓝 (∫ t, h t * ⟪v,V t u⟫)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖h t‖ * (‖v‖ * ‖u‖))
    · refine Eventually.of_forall fun r => ?_
      exact hh.aestronglyMeasurable.mul ((continuous_corr χ r).aestronglyMeasurable.mul
        (continuous_const.inner (hV u)).aestronglyMeasurable)
    · refine Eventually.of_forall fun r => Eventually.of_forall fun t => ?_
      rw [norm_mul,norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      apply (mul_le_mul (corr_norm hc r t) (norm_inner_le_norm _ _)
        (norm_nonneg _) zero_le_one).trans
      rw [one_mul,LinearIsometryEquiv.norm_map]
    · exact hh.norm.mul_const _
    · refine Eventually.of_forall fun t => ?_
      simpa only [one_mul] using (tendsto_const_nhds (x := h t)).mul
        ((corr_limit hc t).mul (tendsto_const_nhds (x := ⟪v,V t u⟫)))
  apply le_of_tendsto lim.norm
  filter_upwards [self_mem_nhdsWithin] with r hr
  have ht := regular_bound hh hb r (packet V hV χ r v) (packet V hV χ r u)
  simp_rw [packet_inner V hV hA χ (show r ≠ 0 from hr)] at ht
  exact ht.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (packet_norm V hV hc r v) (packet_norm V hV hc r u) (norm_nonneg _)
      (norm_nonneg _)) ((norm_nonneg _).trans (hb 0)))

omit [CompleteSpace H] in
include hV in
theorem integrable_action {h : (ι → ℝ) → ℂ} (hh : Integrable h volume) (u : H) :
    Integrable (fun t => h t • V t u) volume := by
  apply (hh.norm.mul_const ‖u‖).mono'
    (hh.aestronglyMeasurable.smul (hV u).aestronglyMeasurable)
  refine Eventually.of_forall fun t => ?_
  change ‖h t • V t u‖ ≤ ‖h t‖ * ‖u‖
  rw [norm_smul,LinearIsometryEquiv.norm_map]

include hV hA in
theorem transference {h : (ι → ℝ) → ℂ} (hh : Integrable h volume)
    {B : ℝ} (hb : FourierBound h B) (u : H) :
    ‖∫ t, h t • V t u‖ ≤ B * ‖u‖ := by
  let v : H := ∫ t, h t • V t u
  have hp : ‖⟪v,v⟫‖ ≤ B * (‖v‖ * ‖u‖) := by
    conv_lhs => arg 1;arg 2;change ∫ t, h t • V t u
    rw [← integral_inner (integrable_action V hV hh u)]
    simp_rw [inner_smul_right]
    exact pairing_bound V hV hA hh hb v u
  change ‖v‖ ≤ _
  rcases (norm_nonneg v).eq_or_lt with he|hl
  · rw [← he]
    exact mul_nonneg ((norm_nonneg _).trans (hb 0)) (norm_nonneg _)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg
    (norm_nonneg v)] at hp
  apply le_of_mul_le_mul_left _ hl
  linarith only [hp]

#print axioms transference
end Transfer

namespace FlatData
open Oscillator
variable {ρ ι : Type*} [Fintype ρ] [Fintype ι] {n : ℕ} (D : FlatData ι n)

/-- The operator estimate for each oscillator index, conditional on Proposition 1.3. -/
theorem kernel_operator_bound {B : ℝ} (h : ScalarEstimate ι ρ B) (a : ρ → ι → ℝ)
    (ha : ∀ j i, 0 ≤ a j i) (k : ρ → ℕ) (θ ε M : ι → ℝ)
    (he : ∀ i, 0 < ε i) (hM : ∀ i, ε i < M i) (f : FlatSpace n) :
    ‖∫ t, kernel D.cubic a k θ ε M t • D.U t f‖ ≤ B * ‖f‖ := by
  obtain ⟨_,hi,hb⟩ := D.kernel_spec h a ha k θ ε M he hM
  exact Transfer.transference D.U D.continuous_U D.U_add hi hb f

#print axioms kernel_operator_bound
end FlatData
end Flandrin.FixedCount
