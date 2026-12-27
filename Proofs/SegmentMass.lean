module
public import SegmentBoundary
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

/-!
Uniform control on short intervals for the square-root term in bp:interior.
The estimate depends only on the interval length and the segment length.
-/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology

private lemma intervalIntegrable_inv_sqrt_abs (l r : ℝ) :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt |x|)⁻¹) volume l r := by
  simpa using intervalIntegrable_inv_sqrt_abs_sub 0 l r

private lemma integral_inv_sqrt_abs_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (∫ x : ℝ in 0..r, (Real.sqrt |x|)⁻¹) = 2 * Real.sqrt r := by
  have hd (x : ℝ) (hx : x ∈ Ioo 0 r) :
      HasDerivAt (fun y => 2 * Real.sqrt y) (Real.sqrt |x|)⁻¹ x := by
    rw [abs_of_pos hx.1]
    convert (Real.hasDerivAt_sqrt hx.1.ne').const_mul 2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr (by fun_prop) hd
    (intervalIntegrable_inv_sqrt_abs 0 r)]
  simp

private lemma integral_inv_sqrt_abs (r : ℝ) :
    (∫ x : ℝ in 0..r, (Real.sqrt |x|)⁻¹) = 2 * (Real.sqrt r - Real.sqrt (-r)) := by
  rcases le_total 0 r with hr | hr
  · rw [integral_inv_sqrt_abs_nonneg hr, Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr hr), sub_zero]
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := r)
    (fun x : ℝ => (Real.sqrt |x|)⁻¹)
  simp only [abs_neg, neg_zero] at h
  rw [h, intervalIntegral.integral_symm 0, integral_inv_sqrt_abs_nonneg (neg_nonneg.mpr hr),
    Real.sqrt_eq_zero_of_nonpos hr]
  ring

private lemma sqrt_diff_le {s t : ℝ} (hst : s ≤ t) :
    Real.sqrt t - Real.sqrt s ≤ Real.sqrt (t - s) := by
  rw [sub_le_iff_le_add, Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hs : s ≤ Real.sqrt s ^ 2 := by rw [Real.sq_sqrt']; exact le_max_left _ _
  nlinarith [Real.sq_sqrt (sub_nonneg.mpr hst),
    mul_nonneg (Real.sqrt_nonneg (t - s)) (Real.sqrt_nonneg s)]

theorem integral_inv_sqrt_abs_sub_le (a : ℝ) {l r : ℝ} (hlr : l ≤ r) :
    (∫ x : ℝ in l..r, (Real.sqrt |x - a|)⁻¹) ≤ 4 * Real.sqrt (r - l) := by
  rw [intervalIntegral.integral_comp_sub_right (fun x => (Real.sqrt |x|)⁻¹) a,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_inv_sqrt_abs (l - a) 0) (intervalIntegrable_inv_sqrt_abs 0 (r - a)),
    intervalIntegral.integral_symm 0 (l - a), integral_inv_sqrt_abs, integral_inv_sqrt_abs]
  have h₁ := sqrt_diff_le (sub_le_sub_right hlr a)
  have h₂ := sqrt_diff_le (neg_le_neg (sub_le_sub_right hlr a))
  rw [show r - a - (l - a) = r - l by ring] at h₁
  rw [show -(l - a) - -(r - a) = r - l by ring] at h₂
  linarith

theorem integral_segmentRootMajorant_le (a b : ℝ) {l r : ℝ} (hlr : l ≤ r) :
    (∫ x in l..r, segmentRootMajorant a b x) ≤
      r - l + 4 * Real.sqrt (b - a) * Real.sqrt (r - l) := by
  have hi := (intervalIntegrable_inv_sqrt_abs_sub a l r).add
    (intervalIntegrable_inv_sqrt_abs_sub b l r)
  unfold segmentRootMajorant
  rw [intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul _),
    intervalIntegral.integral_const, smul_eq_mul, mul_one, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (intervalIntegrable_inv_sqrt_abs_sub a l r)
      (intervalIntegrable_inv_sqrt_abs_sub b l r)]
  have h := add_le_add (integral_inv_sqrt_abs_sub_le a hlr) (integral_inv_sqrt_abs_sub_le b hlr)
  linarith [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (b - a))]

#print axioms integral_segmentRootMajorant_le

theorem continuous_segmentRoot_deriv_above (a b : ℝ) {s : ℝ} (hs : 0 < s) :
    Continuous (fun x : ℝ => deriv (segmentRoot a b) (x + s * Complex.I)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  have hz : 0 < ((x : ℂ) + s * Complex.I).im := by simpa using hs
  exact (analyticAt_segmentRoot (a := a) (b := b) (segment_slitPlane hz)).deriv.continuousAt.comp
    (f := fun u : ℝ => (u : ℂ) + s * Complex.I) (by fun_prop)

/-- Quantitative nonconcentration on every interval, including intervals that
straddle one or both moving endpoints. -/
theorem integral_norm_deriv_segmentRoot_le {a b l r s : ℝ} (hab : a < b) (hlr : l ≤ r)
    (hs : 0 < s) :
    (∫ x : ℝ in l..r, ‖deriv (segmentRoot a b) (x + s * Complex.I)‖) ≤
      r - l + 4 * Real.sqrt (b - a) * Real.sqrt (r - l) := by
  apply le_trans _ (integral_segmentRootMajorant_le a b hlr)
  apply intervalIntegral.integral_mono_ae hlr
    ((continuous_segmentRoot_deriv_above a b hs).norm.intervalIntegrable l r)
    (intervalIntegrable_segmentRootMajorant a b l r)
  have ha : ∀ᵐ x : ℝ, x ≠ a := by simp [ae_iff, measure_singleton]
  have hb : ∀ᵐ x : ℝ, x ≠ b := by simp [ae_iff, measure_singleton]
  filter_upwards [ha, hb] with x hx hy
  have hz : 0 < ((x : ℂ) + s * Complex.I).im := by simpa using hs
  simpa using norm_deriv_segmentRoot_le hab hz (by simpa using hx) (by simpa using hy)

#print axioms integral_norm_deriv_segmentRoot_le

end Wigner.Fock
