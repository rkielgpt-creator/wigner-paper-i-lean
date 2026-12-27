module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.MetricSpace.Cauchy
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Scalar sine-integral control for Trapasso Proposition 3.2

Independent mathematical formalization of the elementary scalar bound used
in S. Ivan Trapasso, *Uniform bounds for Wigner integrals over planar convex
sets*, arXiv:2612.40076v1, Proposition 3.2 (proof, PDF p.6). Mathlib's
continuous sinc has the correct removable value at zero. We prove the
uniform bound, a quantitative tail estimate, and existence of its
improper integral limit; this module does NOT yet identify the limit
with π/2. It therefore does not assert the full graph-cutoff kernel
representation, or the uniform convex graph analytic bound.

-/
noncomputable section
namespace Wigner.PaperOneTrapasso
open Real Set MeasureTheory Filter
open scoped Interval Topology

def sinePrimitiveDot (x : ℝ) : ℝ := ∫ t in 0..x, Real.sinc t

/-- The original sinc is the continuous version at zero. -/
theorem sinePrimitive_diff_dot (a b : ℝ) :
    sinePrimitiveDot b - sinePrimitiveDot a = ∫ t in a..b, Real.sinc t := by
  unfold sinePrimitiveDot
  have ht := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (Real.continuous_sinc.intervalIntegrable 0 a)
    (Real.continuous_sinc.intervalIntegrable a b)
  linarith

/-- Exact integration by parts for the positive-tail sinc. -/
theorem sineTail_parts_dot {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, Real.sinc t) =
      (-b⁻¹)*Real.cos b + a⁻¹*Real.cos a -
        ∫ t in a..b, (t^2)⁻¹*Real.cos t := by
  have hne (t : ℝ) (ht : t ∈ uIcc a b) : t ≠ 0 := by
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  have hInvSq : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (uIcc a b) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun t ht => pow_ne_zero 2 (hne t ht))
  have hD₁ (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => t⁻¹) (-(t^2)⁻¹) t := hasDerivAt_inv (hne t ht)
  have hD₂ (t : ℝ) (_ht : t ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => -Real.cos t) (Real.sin t) t := by
    simpa only [neg_one_mul, neg_neg] using (Real.hasDerivAt_cos t).const_mul (-1)
  have hParts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    hD₁ hD₂ hInvSq.neg.intervalIntegrable (Real.continuous_sin.intervalIntegrable a b)
  have hS : (∫ t in a..b, Real.sinc t) = ∫ t in a..b, t⁻¹*Real.sin t := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Real.sinc_of_ne_zero (hne t ht),div_eq_mul_inv,mul_comm]
  rw [hS,hParts]
  simp

/-- Exact elementary positive integral of the tail majorant. -/
theorem inverseSquare_interval_dot {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, (t^2)⁻¹) = a⁻¹-b⁻¹ := by
  have hne (t : ℝ) (ht : t ∈ uIcc a b) : t ≠ 0 := by
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  have hC : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (uIcc a b) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun t ht => pow_ne_zero 2 (hne t ht))
  have hD (t : ℝ) (ht : t ∈ uIcc a b) :
      HasDerivAt (fun t : ℝ => -t⁻¹) ((t^2)⁻¹) t := by
    simpa only [neg_one_mul, neg_neg] using (hasDerivAt_inv (hne t ht)).const_mul (-1)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hD hC.intervalIntegrable
  calc
    _ = -b⁻¹ - (-a⁻¹) := h
    _ = _ := by ring

/-- Absolute tail error at most 2/a, independent of b. -/
theorem sineTail_abs_le_dot {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, Real.sinc t| ≤ 2/a := by
  have hb : 0 < b := ha.trans_le hab
  have hne (t : ℝ) (ht : t ∈ uIcc a b) : t ≠ 0 := by
    rw [uIcc_of_le hab] at ht
    exact (ha.trans_le ht.1).ne'
  have hC : ContinuousOn (fun t : ℝ => (t^2)⁻¹) (uIcc a b) :=
    (continuous_id.pow 2).continuousOn.inv₀ (fun t ht => pow_ne_zero 2 (hne t ht))
  have hCos : |∫ t in a..b, (t^2)⁻¹*Real.cos t| ≤ a⁻¹-b⁻¹ := by
    calc
      _ ≤ ∫ t in a..b, |(t^2)⁻¹*Real.cos t| :=
        intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, (t^2)⁻¹ := by
        apply intervalIntegral.integral_mono_on hab
          ((continuous_id.abs : Continuous (fun x : ℝ => |x|)).comp_continuousOn
            (hC.mul Real.continuous_cos.continuousOn)).intervalIntegrable
          hC.intervalIntegrable
        intro t ht
        change |(t^2)⁻¹ * Real.cos t| ≤ (t^2)⁻¹
        rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (sq_nonneg t))]
        simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one t) (inv_nonneg.mpr (sq_nonneg t))
      _ = _ := inverseSquare_interval_dot ha hab
  have hba : |(-b⁻¹)*Real.cos b| ≤ b⁻¹ := by
    rw [abs_mul,abs_neg,abs_of_nonneg (inv_nonneg.mpr hb.le)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one b) (inv_nonneg.mpr hb.le)
  have haa : |a⁻¹*Real.cos a| ≤ a⁻¹ := by
    rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr ha.le)]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (Real.abs_cos_le_one a) (inv_nonneg.mpr ha.le)
  rw [sineTail_parts_dot ha hab]
  calc
    _ ≤ |(-b⁻¹)*Real.cos b + a⁻¹*Real.cos a| +
        |∫ t in a..b, (t^2)⁻¹*Real.cos t| := abs_sub _ _
    _ ≤ (|(-b⁻¹)*Real.cos b|+|a⁻¹*Real.cos a|) +
        |∫ t in a..b, (t^2)⁻¹*Real.cos t| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ ≤ (b⁻¹+a⁻¹) + (a⁻¹-b⁻¹) := add_le_add (add_le_add hba haa) hCos
    _ = 2/a := by rw [div_eq_mul_inv];ring

/-- A global bound on the sinc primitive, using the small bounded piece
and one positive-tail integration by parts. -/
theorem sinePrimitive_abs_le_nonneg_dot {x : ℝ} (hx : 0 ≤ x) :
    |sinePrimitiveDot x| ≤ 3 := by
  have hSmall (y : ℝ) (hy : 0 ≤ y) : |sinePrimitiveDot y| ≤ y := by
    unfold sinePrimitiveDot
    calc
      _ ≤ ∫ t in 0..y, |Real.sinc t| := intervalIntegral.abs_integral_le_integral_abs hy
      _ ≤ ∫ _t in 0..y, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on hy (Real.continuous_sinc.abs.intervalIntegrable 0 y)
          (continuous_const.intervalIntegrable 0 y)
        intro t _ht
        exact Real.abs_sinc_le_one t
      _ = y := by simp
  by_cases h : x ≤ 1
  · exact (hSmall x hx).trans (h.trans (by norm_num))
  · have hx' : 1 ≤ x := le_of_lt (lt_of_not_ge h)
    have hAdd : sinePrimitiveDot x = sinePrimitiveDot 1 + ∫ t in 1..x, Real.sinc t := by
      linarith [sinePrimitive_diff_dot 1 x]
    rw [hAdd]
    have hTail := sineTail_abs_le_dot (a:=1) (by norm_num) hx'
    exact (abs_add_le _ _).trans (by linarith [hSmall 1 zero_le_one])

theorem sinePrimitive_odd_dot (x : ℝ) : sinePrimitiveDot (-x) = -sinePrimitiveDot x := by
  have h := intervalIntegral.integral_comp_neg (a:=0) (b:=x) Real.sinc
  have h' : (∫ t in 0..x, Real.sinc t) = -(∫ t in 0..(-x), Real.sinc t) := by
    calc
      _ = ∫ t in (-x)..0, Real.sinc t := by simpa only [Real.sinc_neg,neg_zero] using h
      _ = _ := intervalIntegral.integral_symm _ _
  unfold sinePrimitiveDot
  linarith

theorem sinePrimitive_abs_le_dot (x : ℝ) : |sinePrimitiveDot x| ≤ 3 := by
  by_cases hx : 0 ≤ x
  · exact sinePrimitive_abs_le_nonneg_dot hx
  · have h := sinePrimitive_abs_le_nonneg_dot (x:=(-x)) (by linarith)
    simpa only [sinePrimitive_odd_dot,abs_neg] using h

/-- A two-sided uniform bound, also when the scaled interval reverses
orientation (negative Fourier variable). -/
theorem sineIntegral_abs_le_dot (a b : ℝ) :
    |∫ t in a..b, Real.sinc t| ≤ 6 := by
  rw [← sinePrimitive_diff_dot]
  exact (abs_sub _ _).trans (by linarith [sinePrimitive_abs_le_dot a,sinePrimitive_abs_le_dot b])

/-- The improper integral limit really exists. Its value π/2 is a
separate remaining scalar calculation, not assumed here. -/
theorem sinePrimitive_tendsto_exists_dot :
    ∃ L : ℝ, Tendsto sinePrimitiveDot atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  let N : ℝ := 2/ε+1
  have hN : 0 < N := by dsimp [N];positivity
  have hSmall (t : ℝ) (ht : N ≤ t) : 2/t < ε := by
    have ht0 := hN.trans_le ht
    apply (div_lt_iff₀ ht0).mpr
    have hEq : ε * (2/ε) = 2 := by field_simp [hε.ne']
    dsimp [N] at ht
    have hMul := mul_le_mul_of_nonneg_left ht hε.le
    rw [mul_add,hEq,mul_one] at hMul
    linarith
  refine ⟨N,?_⟩
  intro m hm n hn
  rcases le_total m n with hmn|hnm
  · rw [Real.dist_eq,abs_sub_comm,sinePrimitive_diff_dot]
    exact (sineTail_abs_le_dot (hN.trans_le hm) hmn).trans_lt (hSmall m hm)
  · rw [Real.dist_eq,sinePrimitive_diff_dot]
    exact (sineTail_abs_le_dot (hN.trans_le hn) hnm).trans_lt (hSmall n hn)

#print axioms sinePrimitive_diff_dot
#print axioms sineTail_parts_dot
#print axioms inverseSquare_interval_dot
#print axioms sineTail_abs_le_dot
#print axioms sinePrimitive_abs_le_nonneg_dot
#print axioms sinePrimitive_odd_dot
#print axioms sinePrimitive_abs_le_dot
#print axioms sineIntegral_abs_le_dot
#print axioms sinePrimitive_tendsto_exists_dot
end Wigner.PaperOneTrapasso
