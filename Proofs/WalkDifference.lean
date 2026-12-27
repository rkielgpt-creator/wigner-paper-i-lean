module
public import WalkMask
public import WalkIndicator

@[expose] public section

/-!
# The operator norm of a difference of localization masks

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar
team's walk.tex 112-116 at 5460dd1c. We apply the detection project's
Wigner matrix estimate to a signed difference in L², keeping the same
constant as in setup.tex 13-18. We use Account 5's localization and
Hermite Parseval identity.
-/
noncomputable section
namespace Wigner.Walk
open MeasureTheory Wigner.Fock Wigner.Strip.Interior Real Filter Topology

def maskVector {K : Set ℂ} (hk : IsCompact K) :=
  indicatorConstLp (μ := volume) 2 hk.measurableSet hk.measure_lt_top.ne (1 : ℂ)

lemma mask_entry {h : ℝ} (hh : 0 < h) {K : Set ℂ} (hk : IsCompact K) (i : ℕ × ℕ) : inner ℂ (maskVector hk) (matrixLp hh i) =
    inner ℂ (hermiteLp hh i.2) (localization hh hk (hermiteLp hh i.1)) := by
  rw [maskVector, localization_inner, L2.inner_indicatorConstLp_eq_setIntegral_inner]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (matrixWave_memLp hh i).coeFn_toLp] with z hz
  rw [matrixLp, hz, RCLike.inner_apply, map_one, mul_one]
  rfl

theorem localization_dist {h : ℝ} (hh : 0 < h) {K L : Set ℂ} (hk : IsCompact K)
    (hl : IsCompact L) :
    dist (localization hh hk) (localization hh hl) ≤
      √((2 * π * h)⁻¹) * dist (maskVector hk) (maskVector hl) := by
  rw [dist_eq_norm, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg (maskVector hk - maskVector hl)),
    ← Real.sqrt_mul (by positivity)]
  let A := localization hh hk - localization hh hl
  suffices hs : ∀ s : Finset ℕ, ∑ i ∈ s, ‖A (hermiteBasis hh i)‖ ^ 2 ≤
      (2 * π * h)⁻¹ * ‖maskVector hk - maskVector hl‖ ^ 2 from
    (compact_norm_of_column_bound (hermiteBasis hh) hs).2
  intro s
  rw [hermiteBasis_coe]
  have hlim : Tendsto (fun t : Finset ℕ => ∑ i ∈ s, ∑ j ∈ t,
      ‖inner ℂ (hermiteLp hh j) (A (hermiteLp hh i))‖ ^ 2) atTop
      (𝓝 (∑ i ∈ s, ‖A (hermiteLp hh i)‖ ^ 2)) :=
    tendsto_finsetSum _ fun i _ => hermite_parseval hh (A (hermiteLp hh i))
  apply le_of_tendsto hlim
  filter_upwards with t
  have hB := scaled_bessel (c := (2 * π * h)⁻¹) (by positivity)
    (matrixLp hh) (matrix_inner hh) (maskVector hk - maskVector hl) (s ×ˢ t)
  have he (f : WaveSpace) : A f = localization hh hk f - localization hh hl f := rfl
  simpa only [he, inner_sub_right, Finset.sum_product,
    inner_sub_left, mask_entry] using hB

#print axioms localization_dist
theorem continuous_scaled_localization {K : Set ℂ} (hk : IsCompact K) :
    Continuous (fun b : ℝ => localization one_pos (scaled_compact hk b)) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hc : Continuous (fun b : ℝ => maskVector (scaled_compact hk b)) :=
    continuous_indicator_scale hk
  have ht := (hc.continuousAt (x := a)).tendsto
  have hd := (tendsto_iff_dist_tendsto_zero.mp ht).const_mul (√((2 * π * 1)⁻¹))
  rw [mul_zero] at hd
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun b => localization_dist one_pos (scaled_compact hk b) (scaled_compact hk a)) hd

#print axioms continuous_scaled_localization
end Wigner.Walk
