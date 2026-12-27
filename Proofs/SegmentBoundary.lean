module
public import SemicircleCauchy
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section

/-!
The branch in the upper half-plane Cauchy formula extends continuously to
the closed segment. Its derivative admits a locally integrable majorant
independent of the height above the real axis.
-/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Set Filter Topology

/-- The principal root is positive on the open segment. Multiply by i for the
upper half-plane branch of the square root of (z−a)(z−b). -/
def segmentRoot (a b : ℝ) (z : ℂ) : ℂ := Complex.sqrt ((z - a) * (b - z))

theorem segmentRoot_sq (a b : ℝ) (z : ℂ) :
    segmentRoot a b z ^ 2 = (z - a) * (b - z) := by
  rw [segmentRoot, Complex.sqrt, ← Complex.cpow_mul_ofNat,
    inv_mul_cancel₀ (by norm_num), Complex.cpow_one]

theorem norm_segmentRoot (a b : ℝ) (z : ℂ) :
    ‖segmentRoot a b z‖ = Real.sqrt ‖z - a‖ * Real.sqrt ‖z - b‖ := by
  rw [← Real.sqrt_mul (norm_nonneg _), norm_sub_rev z (b : ℂ), ← norm_mul,
    ← segmentRoot_sq, norm_pow, Real.sqrt_sq (norm_nonneg _)]

open scoped ComplexOrder in
theorem segmentRoot_real {a b x : ℝ} (hx : x ∈ Icc a b) :
    segmentRoot a b (x : ℂ) = ↑(Real.sqrt ((x - a) * (b - x))) := by
  have h := mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  rw [segmentRoot, ← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.sqrt_of_nonneg (Complex.zero_le_real.mpr h), Complex.ofReal_re]

theorem continuousAt_segmentRoot_real {a b x : ℝ} (hx : x ∈ Icc a b) :
    ContinuousAt (segmentRoot a b) (x : ℂ) := by
  have h : 0 ≤ (((x : ℂ) - a) * (b - (x : ℂ))).re := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
  exact (Complex.continuousAt_cpow_const_of_re_pos (w := (2 : ℂ)⁻¹)
    (Or.inl h) (by simp)).comp (f := fun z : ℂ => (z - a) * (b - z)) (by fun_prop)

/-- Upper half-plane limit at every point of the closed segment, with no
restriction on the direction of approach. -/
theorem segment_cauchy_tendsto {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    Tendsto (fun z : ℂ => ∫ u : ℝ in a..b, (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) / (z - u))
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ))
      (𝓝 ((π : ℂ) * (x - ((a + b) / 2 : ℝ) -
        Complex.I * (↑(Real.sqrt ((x - a) * (b - x))) : ℂ)))) := by
  have hc : ContinuousAt (fun z : ℂ =>
      (π : ℂ) * (z - ((a + b) / 2 : ℝ) - Complex.I * segmentRoot a b z)) (x : ℂ) :=
    continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).sub
      (continuousAt_const.mul (continuousAt_segmentRoot_real hx)))
  rw [← segmentRoot_real hx]
  refine (hc.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (segment_cauchy hab hz).symm

#print axioms segment_cauchy_tendsto

theorem segment_slitPlane {a b : ℝ} {z : ℂ} (hz : 0 < z.im) :
    (z - a) * (b - z) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_cases h : a + b = 2 * z.re
  · left
    simp only [Complex.mul_re, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im]
    have he : b - z.re = z.re - a := by linarith
    rw [he]
    nlinarith [sq_nonneg (z.re - a)]
  · right
    have he : ((z - a) * (b - z)).im = (a + b - 2 * z.re) * z.im := by
      simp only [Complex.mul_im, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [he]
    exact mul_ne_zero (sub_ne_zero.mpr h) hz.ne'

theorem segment_slitPlane_real {a b x : ℝ} (hx : x ∈ Ioo a b) :
    ((x : ℂ) - a) * (b - (x : ℂ)) ∈ Complex.slitPlane := by
  rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
    Complex.mem_slitPlane_iff, Complex.ofReal_re]
  exact Or.inl (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))

theorem hasDerivAt_segmentRoot {a b : ℝ} {z : ℂ}
    (h : (z - a) * (b - z) ∈ Complex.slitPlane) :
    HasDerivAt (segmentRoot a b) ((((a + b) / 2 : ℝ) - z) / segmentRoot a b z) z := by
  have hd : HasDerivAt (fun y : ℂ => (y - a) * (b - y))
      (1 * (b - z) + (z - a) * (-1)) z :=
    ((hasDerivAt_id' z).sub_const (a : ℂ)).mul ((hasDerivAt_id' z).const_sub (b : ℂ))
  have hd' := hd.cpow_const (c := (2 : ℂ)⁻¹) h
  rw [show (2 : ℂ)⁻¹ - 1 = -(2 : ℂ)⁻¹ by norm_num, Complex.cpow_neg] at hd'
  unfold segmentRoot Complex.sqrt
  convert hd' using 1
  push_cast
  ring

theorem analyticAt_segmentRoot {a b : ℝ} {z : ℂ}
    (h : (z - a) * (b - z) ∈ Complex.slitPlane) :
    AnalyticAt ℂ (segmentRoot a b) z := by
  let s := (fun y : ℂ => (y - a) * (b - y)) ⁻¹' Complex.slitPlane
  have hd : DifferentiableOn ℂ (segmentRoot a b) s := fun _ hy =>
    (hasDerivAt_segmentRoot hy).differentiableAt.differentiableWithinAt
  exact hd.analyticAt ((Complex.isOpen_slitPlane.preimage
    (show Continuous (fun y : ℂ => (y - a) * (b - y)) by fun_prop)).mem_nhds h)

#print axioms hasDerivAt_segmentRoot
#print axioms analyticAt_segmentRoot

/-- A height-independent majorant. Its endpoint values are immaterial. -/
def segmentRootMajorant (a b x : ℝ) : ℝ :=
  1 + Real.sqrt (b - a) / 2 * ((Real.sqrt |x - a|)⁻¹ + (Real.sqrt |x - b|)⁻¹)

private lemma sqrt_ratio_le {p q d : ℝ} (hp : 0 < p) (hq : 0 < q) (hd : 0 ≤ d)
    (h : p ≤ q + d) :
    p / (Real.sqrt p * Real.sqrt q) ≤ 1 + Real.sqrt d * (Real.sqrt q)⁻¹ := by
  have hs : Real.sqrt p ≤ Real.sqrt q + Real.sqrt d := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [Real.sq_sqrt hq.le, Real.sq_sqrt hd,
      mul_nonneg (Real.sqrt_nonneg q) (Real.sqrt_nonneg d)]
  have hq' : 0 < Real.sqrt q := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc
    p = Real.sqrt p * Real.sqrt p := by rw [← sq, Real.sq_sqrt hp.le]
    _ ≤ Real.sqrt p * (Real.sqrt q + Real.sqrt d) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ = _ := by field_simp

private lemma sqrt_endpoint_le {z : ℂ} {a : ℝ} (ha : z.re ≠ a) :
    0 < ‖z - a‖ ∧ (Real.sqrt ‖z - a‖)⁻¹ ≤ (Real.sqrt |z.re - a|)⁻¹ := by
  have h : |z.re - a| ≤ ‖z - a‖ := by
    simpa only [Complex.sub_re, Complex.ofReal_re] using Complex.abs_re_le_norm (z - a)
  have hpos := abs_pos.mpr (sub_ne_zero.mpr ha)
  exact ⟨hpos.trans_le h, inv_anti₀ (Real.sqrt_pos.mpr hpos) (Real.sqrt_le_sqrt h)⟩

/-- Uniform in the height above the line and valid on both sides of the endpoints. -/
theorem norm_deriv_segmentRoot_le {a b : ℝ} (hab : a < b) {z : ℂ} (hz : 0 < z.im)
    (ha : z.re ≠ a) (hb : z.re ≠ b) :
    ‖deriv (segmentRoot a b) z‖ ≤ segmentRootMajorant a b z.re := by
  rw [(hasDerivAt_segmentRoot (a := a) (b := b) (segment_slitPlane hz)).deriv,
    norm_div, norm_segmentRoot]
  obtain ⟨hp, ha'⟩ := sqrt_endpoint_le ha
  obtain ⟨hq, hb'⟩ := sqrt_endpoint_le hb
  have hd : ‖(b : ℂ) - a‖ = b - a := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hab)]
  have hpq := norm_sub_le_norm_sub_add_norm_sub z (b : ℂ) (a : ℂ)
  have hqp := norm_sub_le_norm_sub_add_norm_sub z (a : ℂ) (b : ℂ)
  rw [hd] at hpq
  rw [norm_sub_rev (a : ℂ) (b : ℂ), hd] at hqp
  have h₁ := sqrt_ratio_le hp hq (sub_nonneg.mpr hab.le) hpq
  have h₂ := sqrt_ratio_le hq hp (sub_nonneg.mpr hab.le) hqp
  rw [mul_comm (Real.sqrt ‖z - b‖) (Real.sqrt ‖z - a‖)] at h₂
  have hm : ‖(((a + b) / 2 : ℝ) : ℂ) - z‖ ≤ (‖z - a‖ + ‖z - b‖) / 2 := by
    rw [norm_sub_rev, show z - (((a + b) / 2 : ℝ) : ℂ) =
        ((z - a) + (z - b)) / 2 by push_cast; ring, norm_div]
    simpa using div_le_div_of_nonneg_right (norm_add_le (z - a) (z - b))
      (by norm_num : (0 : ℝ) ≤ 2)
  refine (div_le_div_of_nonneg_right hm (by positivity)).trans ?_
  calc
    _ ≤ 1 + Real.sqrt (b - a) / 2 *
        ((Real.sqrt ‖z - a‖)⁻¹ + (Real.sqrt ‖z - b‖)⁻¹) := by
      rw [div_right_comm, add_div]
      linarith
    _ ≤ segmentRootMajorant a b z.re := by
      unfold segmentRootMajorant
      exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add ha' hb') (by positivity)) _

#print axioms norm_deriv_segmentRoot_le

theorem intervalIntegrable_inv_sqrt_abs_sub (a l r : ℝ) :
    IntervalIntegrable (fun x : ℝ => (Real.sqrt |x - a|)⁻¹) volume l r := by
  have h := (intervalIntegral.intervalIntegrable_cpow'
    (a := l - a) (b := r - a) (r := ((-(1 / 2) : ℝ) : ℂ)) (by norm_num)).norm
  have h' := h.comp_sub_right a
  rw [sub_add_cancel, sub_add_cancel] at h'
  simpa only [Complex.norm_cpow_real, Complex.norm_real, Real.norm_eq_abs,
    Real.rpow_neg (abs_nonneg _), ← Real.sqrt_eq_rpow] using h'

theorem intervalIntegrable_segmentRootMajorant (a b l r : ℝ) :
    IntervalIntegrable (segmentRootMajorant a b) volume l r := by
  exact intervalIntegrable_const.add (((intervalIntegrable_inv_sqrt_abs_sub a l r).add
    (intervalIntegrable_inv_sqrt_abs_sub b l r)).const_mul _)

#print axioms intervalIntegrable_segmentRootMajorant

/-- Holomorphic derivative of the actual integral, without interchanging a
singular integral and a derivative at a boundary point. -/
theorem hasDerivAt_segment_cauchy {a b : ℝ} (hab : a < b) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun y : ℂ => ∫ u : ℝ in a..b, (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) / (y - u))
      ((π : ℂ) * (1 - Complex.I * deriv (segmentRoot a b) z)) z := by
  have hd := (hasDerivAt_segmentRoot (a := a) (b := b)
    (segment_slitPlane hz)).differentiableAt.hasDerivAt
  apply ((((hasDerivAt_id' z).sub_const (((a + b) / 2 : ℝ) : ℂ)).fun_sub
    (hd.const_mul Complex.I)).const_mul (π : ℂ)).congr_of_eventuallyEq
  filter_upwards [Complex.continuous_im.continuousAt.eventually
    (lt_mem_nhds hz)] with w hw
  exact segment_cauchy hab hw

/-- The derivative of the unweighted Cauchy transform has real boundary
value π on the open segment. -/
theorem segment_cauchy_deriv_tendsto_re {a b x : ℝ} (hx : x ∈ Ioo a b) :
    Tendsto (fun z : ℂ =>
      (deriv (fun y : ℂ => ∫ u : ℝ in a..b,
        (↑(Real.sqrt ((u - a) * (b - u))) : ℂ) / (y - u)) z).re)
      (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 π) := by
  have hc : ContinuousAt (fun z : ℂ =>
      ((π : ℂ) * (1 - Complex.I * deriv (segmentRoot a b) z)).re) (x : ℂ) := by
    have hd := (analyticAt_segmentRoot (segment_slitPlane_real hx)).deriv.continuousAt
    fun_prop
  have he : ((π : ℂ) * (1 - Complex.I * deriv (segmentRoot a b) (x : ℂ))).re = π := by
    rw [(hasDerivAt_segmentRoot (segment_slitPlane_real hx)).deriv,
      segmentRoot_real (Ioo_subset_Icc_self hx), ← Complex.ofReal_sub, ← Complex.ofReal_div]
    simp
  have ht := hc.tendsto
  rw [he] at ht
  refine (ht.mono_left nhdsWithin_le_nhds).congr' ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact congrArg Complex.re (hasDerivAt_segment_cauchy (hx.1.trans hx.2) hz).deriv.symm

#print axioms hasDerivAt_segment_cauchy
#print axioms segment_cauchy_deriv_tendsto_re

end Wigner.Fock
