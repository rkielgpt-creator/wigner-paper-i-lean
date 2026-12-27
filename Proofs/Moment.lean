module
public import Step

@[expose] public section
namespace Flandrin
open Finset MeasureTheory Set Filter
open scoped BigOperators
noncomputable section
/-- Integrating out the additional clock at fixed, unordered distinct clock
locations. This eliminates the old time-order/simplex decomposition. -/
theorem clock_jumps (s : ℝ) (hs : 0 < s) (S : Finset ℝ) (hS : ∀ u ∈ S, 0 ≤ u) :
    clockAvg s (fun t => ∏ u ∈ S, orient t u) =
      (-1:ℝ)^S.card + 2*∑ u ∈ S, jumpAt S u * Real.exp (-(s*u)) := by
  classical
  let μ := (volume : Measure ℝ).restrict (Ioi (0:ℝ))
  let w (t:ℝ) := s*Real.exp (-(s*t))
  have wi : Integrable w μ := by
    apply Integrable.const_mul
    simpa only [μ,IntegrableOn,neg_mul] using integrableOn_exp_mul_Ioi (a := -s) (neg_lt_zero.mpr hs) 0
  have wc : (∫ t, w t ∂μ) = 1 := by
    change (∫ t in Ioi (0:ℝ), s * Real.exp (-(s*t))) = 1
    rw [integral_const_mul]
    simp_rw [←neg_mul]
    rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hs)]
    simp [hs.ne']
  let k (u t : ℝ) := (Ioi u).indicator w t
  have ki (u : ℝ) : Integrable (k u) μ := wi.indicator measurableSet_Ioi
  have ke (u : ℝ) (hu : u ∈ S) : (∫ t, k u t ∂μ) = Real.exp (-(s*u)) := by
    rw [← clockAvg_tail _ _ hs (hS _ hu)]
    unfold clockAvg
    apply integral_congr_ae
    filter_upwards with t
    by_cases h : u<t <;> simp [k,Set.indicator,w,h]
  let T (u t : ℝ) := jumpAt S u * k u t
  have Ti (u : ℝ) : Integrable (T u) μ := (ki u).const_mul _
  have heq : (fun t => w t * ∏ u ∈ S, orient t u) =ᵐ[μ]
    (fun t => (-1:ℝ)^S.card * w t + 2*∑ u ∈ S, T u t) := by
    have hnot : ∀ᵐ t ∂μ, t ∉ S := by
      rw [ae_iff]
      apply measure_mono_null _ (S.measure_zero μ)
      intro t ht; simpa using ht
    filter_upwards [hnot] with t ht
    rw [parity_jumps S t ht]
    have H : (∑ u ∈ S, T u t) = w t * (∑ u ∈ S, if u<t then jumpAt S u else 0) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      by_cases h : u < t <;> simp [T,k,Set.indicator,h,mul_comm]
    rw [H]
    ring
  change (∫ t, w t * ∏ u ∈ S, orient t u ∂μ) = _
  rw [integral_congr_ae heq, integral_add (wi.const_mul _) ((integrable_finsetSum _ (fun u _ => Ti u)).const_mul _),
    integral_const_mul, wc,mul_one,integral_const_mul,integral_finsetSum _ (fun u _ => Ti u)]
  congr 2
  apply Finset.sum_congr rfl
  intro u hu
  simp [T,integral_const_mul,ke u hu]
#print axioms clock_jumps
end
end Flandrin
