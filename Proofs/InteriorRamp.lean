module
public import InteriorBoundary
public import PoissonRadon
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

@[expose] public section

/-!
The actual Abel-regularized line filter is the real part of the boundary
expression for analytic chord data. The Cauchy derivative is taken at
positive height, where its difference quotients are locally dominated.
-/

noncomputable section
namespace Wigner.Strip.Interior
open Set MeasureTheory Real Filter Topology Wigner.Fock
open scoped Interval

variable {V : Set ℂ} {g : ℂ → ℂ} {a b s t x : ℝ} {z : ℂ} {K : Set ℂ}

/-- Differentiation under the integral at any positive height. Only the
segment itself must be in the domain of the chord factor. -/
theorem normalized_kernel_deriv (hV : Convex ℝ V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hz : 0 < z.im) :
    let D (u : ℝ) := (π : ℂ)⁻¹ *
      (-(↑(Real.sqrt ((u - a) * (b - u))) * g u) / (z - u) ^ 2)
    IntervalIntegrable D volume a b ∧
      HasDerivAt (normalized g a b) (∫ u in a..b, D u) z := by
  let d (u : ℝ) := (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u
  let F (y : ℂ) (u : ℝ) := d u / (y - u)
  let D (y : ℂ) (u : ℝ) := -d u / (y - u) ^ 2
  let S := {y : ℂ | z.im / 2 < y.im}
  have hs : S ∈ 𝓝 z := Complex.continuous_im.continuousAt.eventually
    (lt_mem_nhds (half_lt_self hz))
  have hpos {y : ℂ} (hy : y ∈ S) : 0 < y.im := (half_pos hz).trans hy
  have hn {y : ℂ} (hy : 0 < y.im) (u : ℝ) : y - u ≠ 0 :=
    sub_ne_zero.mpr (ne_of_apply_ne Complex.im (by simpa using hy.ne'))
  have hc : ContinuousOn d [[a,b]] :=
    (show Continuous (fun u : ℝ => (↑(Real.sqrt ((u - a) * (b - u))) : ℂ))
      by fun_prop).continuousOn.mul (hg.continuousOn.comp Complex.continuous_ofReal.continuousOn
        (real_segment_mem hV ha hb))
  have hm : ∀ᶠ y in 𝓝 z, AEStronglyMeasurable (F y) (volume.restrict (Ι a b)) := by
    filter_upwards [hs] with y hy
    exact (weighted_segment_integrable hV hg ha hb (hpos hy)).def'.aestronglyMeasurable
  have hd : ContinuousOn (D z) [[a,b]] := by
    exact hc.neg.div (show Continuous (fun u : ℝ => (z - u) ^ 2) by fun_prop).continuousOn
      (fun u _ => pow_ne_zero _ (hn hz u))
  have hdb : ∀ᵐ u : ℝ, u ∈ Ι a b → ∀ y ∈ S, ‖D y u‖ ≤ ‖d u‖ / (z.im / 2) ^ 2 := by
    refine Eventually.of_forall fun u _ y hy => ?_
    have hlo : z.im / 2 ≤ ‖y - u‖ := by
      have h := Complex.abs_im_le_norm (y - u)
      rw [Complex.sub_im, Complex.ofReal_im, sub_zero, abs_of_pos (hpos hy)] at h
      exact le_trans (le_of_lt hy) h
    unfold D
    rw [norm_div, norm_neg, norm_pow]
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
      (pow_le_pow_left₀ (half_pos hz).le hlo 2)
  have hdiff : ∀ᵐ u : ℝ, u ∈ Ι a b → ∀ y ∈ S, HasDerivAt (fun y => F y u) (D y u) y := by
    refine Eventually.of_forall fun u _ y hy => ?_
    simpa only [zero_mul, mul_one, zero_sub] using!
      (hasDerivAt_const y (d u)).div ((hasDerivAt_id' y).sub_const (u : ℂ)) (hn (hpos hy) u)
  have hi := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := D) hs hm (weighted_segment_integrable hV hg ha hb hz)
    hd.intervalIntegrable.def'.aestronglyMeasurable hdb
    (hc.intervalIntegrable.norm.div_const _) hdiff
  refine ⟨hi.1.const_mul _, ?_⟩
  rw [intervalIntegral.integral_const_mul]
  exact hi.2.const_mul _

#print axioms normalized_kernel_deriv

private lemma ramp_kernel_real (d : ℂ) (hd : d.im = 0) (x u s : ℝ) :
    (2 : ℂ)⁻¹ * (2 * d * (((s ^ 2 - (x - u) ^ 2) /
      (π * (s ^ 2 + (x - u) ^ 2) ^ 2) : ℝ) : ℂ)) =
      ↑(((π : ℂ)⁻¹ * (-d / ((x : ℂ) + s * Complex.I - u) ^ 2)).re) := by
  let y := (x : ℂ) + s * Complex.I - u
  have hre : y.re = x - u := by simp [y]
  have him : y.im = s := by simp [y]
  have hsq : Complex.normSq y = s ^ 2 + (x - u) ^ 2 := by
    rw [Complex.normSq_apply, hre, him]
    ring
  have h₁ : (-d / y ^ 2).re = d.re * (s ^ 2 - (x - u) ^ 2) / (s ^ 2 + (x - u) ^ 2) ^ 2 := by
    rw [Complex.div_re, map_pow, hsq, sq y, Complex.mul_re, hre, him,
      Complex.neg_re, Complex.neg_im, hd]
    ring
  have hd' : (d.re : ℂ) = d := by simpa [hd] using Complex.re_add_im d
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul, h₁]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv, hd']
  ring

/-- For every horizontal coordinate and positive height the Abel complement
is the real part of the differentiated normalized transform. The chord
hypothesis is only an almost-everywhere equality. -/
theorem chordRamp_eq_normalized (hV : Convex ℝ V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V) (hab : a < b)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u))
    (hs : 0 < s) (x : ℝ) :
    1 - (2 : ℂ)⁻¹ * chordRamp s K t x =
      ↑((1 - deriv (normalized g a b) (x + s * Complex.I)).re) := by
  let d (u : ℝ) := (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u
  let k (u : ℝ) := (((s ^ 2 - (x - u) ^ 2) / (π * (s ^ 2 + (x - u) ^ 2) ^ 2) : ℝ) : ℂ)
  let z := (x : ℂ) + s * Complex.I
  have hz : 0 < z.im := by simpa [z] using hs
  let D (u : ℝ) := (π : ℂ)⁻¹ * (-d u / (z - u) ^ 2)
  have hi : IntervalIntegrable D volume a b ∧
      HasDerivAt (normalized g a b) (∫ u in a..b, D u) z :=
    normalized_kernel_deriv hV hg ha hb hz
  have hR : chordRamp s K t x = ∫ u : ℝ in a..b, 2 * d u * k u := by
    rw [intervalIntegral.integral_of_le hab.le, ← integral_indicator measurableSet_Ioc, chordRamp]
    apply integral_congr_ae
    filter_upwards [hL] with u hu
    rw [hu, Set.indicator_mul_left (Ioc a b) (fun v => 2 * d v) k]
    simp only [d, k, mul_assoc]
  let L := Complex.ofRealCLM.comp Complex.reCLM
  have he : (2 : ℂ)⁻¹ * chordRamp s K t x = L (deriv (normalized g a b) z) := by
    rw [hR, ← intervalIntegral.integral_const_mul, hi.2.deriv,
      ← L.intervalIntegral_comp_comm hi.1]
    apply intervalIntegral.integral_congr_ae
    have hne : ∀ᵐ u : ℝ, u ≠ b := by simp [ae_iff, measure_singleton]
    filter_upwards [hne] with u hne hu
    rw [uIoc_of_le hab.le] at hu
    have hu' : u ∈ Ioo a b := ⟨hu.1, lt_of_le_of_ne hu.2 hne⟩
    have hd : (d u).im = 0 := by simp [d, Complex.mul_im, hr u hu']
    exact ramp_kernel_real (d u) hd x u s
  rw [he, Complex.sub_re, Complex.one_re, Complex.ofReal_sub, Complex.ofReal_one]
  rfl

#print axioms chordRamp_eq_normalized

/-- The interior Abel limit for the chord filter in the physical
reconstruction. The point x belongs to the open projection interval. -/
theorem interior_chordRamp (hV : Convex ℝ V) (ho : IsOpen V) (hg : AnalyticOnNhd ℂ g V)
    (ha : (a : ℂ) ∈ V) (hb : (b : ℂ) ∈ V)
    (hr : ∀ y ∈ Ioo a b, (g y).im = 0)
    (hL : chordSlice K t =ᵐ[volume] (Ioc a b).indicator (fun u : ℝ =>
      2 * (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) * g u))
    (hx : x ∈ Ioo a b) :
    Tendsto (fun s => 1 - (2 : ℂ)⁻¹ * chordRamp s K t x)
      (𝓝[>] 0) (𝓝 (↑((interiorF g a b x).re) : ℂ)) := by
  have ht : Tendsto (fun s : ℝ => (x : ℂ) + s * Complex.I)
      (𝓝[>] 0) (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have h : Continuous (fun s : ℝ => (x : ℂ) + s * Complex.I) := by fun_prop
      simpa using h.continuousAt.continuousWithinAt
        (x := (0 : ℝ)) (s := Ioi 0) |>.tendsto
    · filter_upwards [self_mem_nhdsWithin] with s hs
      simpa using hs
  refine ((interior_limit hV ho hg ha hb hr hx).comp ht).ofReal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (chordRamp_eq_normalized hV hg ha hb (hx.1.trans hx.2) hr hL hs x).symm

#print axioms interior_chordRamp

end Wigner.Strip.Interior
