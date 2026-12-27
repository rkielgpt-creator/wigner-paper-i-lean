module
public import WalkScale
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-!
# The rational walk statistic from exponential scale averaging

Theorem 7.1 in `research/manuscript/planar/walk.tex` at
ad762bdcbb1f5a5fc67bc9b81f14acb0f9e21289 (Astra 6.3 bounded-planar researcher).
The argument starts with the endpoint distance squared and signed area.
The physical displaced-parity product formula is separate from this calculation.
-/

open MeasureTheory Filter Set
open scoped Topology ENNReal
noncomputable section

namespace Wigner.Walk

private lemma damped_norm_le {w : ℂ} (hw : 1 ≤ w.re) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖(t : ℂ) ^ k * Complex.exp (-w * t)‖ ≤ t ^ k * Real.exp (-t) := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (pow_nonneg ht _)
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  nlinarith

private lemma damped_integrable {w : ℂ} (hw : 1 ≤ w.re) (k : ℕ) :
    IntegrableOn (fun t : ℝ => (t : ℂ) ^ k * Complex.exp (-w * t)) (Ioi 0) := by
  have hg : IntegrableOn (fun t : ℝ => t ^ k * Real.exp (-t)) (Ioi 0) := by
    simpa only [mul_comm, add_sub_cancel_right, Real.rpow_natCast] using
      Real.GammaIntegral_convergent (show 0 < (k : ℝ) + 1 by positivity)
  refine hg.integrable.mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact damped_norm_le hw k (le_of_lt ht)

private lemma damped_step {w : ℂ} (hw : 1 ≤ w.re) (k : ℕ) :
    -w * (∫ t : ℝ in Ioi 0, (t : ℂ) ^ (k + 1) * Complex.exp (-w * t)) =
      -((k + 1 : ℕ) : ℂ) * (∫ t : ℝ in Ioi 0, (t : ℂ) ^ k * Complex.exp (-w * t)) := by
  let u (t : ℝ) := (t : ℂ) ^ (k + 1)
  let du (t : ℝ) := ((k + 1 : ℕ) : ℂ) * (t : ℂ) ^ k
  let v (t : ℝ) := Complex.exp (-w * t)
  let dv (t : ℝ) := -w * v t
  have hu (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : HasDerivAt u (du t) t := by
    simpa [u, du, Pi.pow_def] using ((hasDerivAt_id' t).ofReal_comp.pow (k + 1))
  have hv (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) : HasDerivAt v (dv t) t := by
    simpa [v, dv, mul_comm] using ((hasDerivAt_id' t).ofReal_comp.const_mul (-w)).cexp
  have huv : IntegrableOn (u * dv) (Ioi 0) := by
    simpa only [u, v, dv, Pi.mul_def, IntegrableOn, mul_left_comm] using
      (damped_integrable hw (k + 1)).integrable.const_mul (-w)
  have hdu : IntegrableOn (du * v) (Ioi 0) := by
    simpa only [du, v, Pi.mul_def, IntegrableOn, mul_assoc] using
      (damped_integrable hw k).integrable.const_mul ((k + 1 : ℕ) : ℂ)
  have hz : Tendsto (u * v) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (u * v) := by unfold u v; fun_prop
    simpa [u] using hc.continuousWithinAt (x := 0) (s := Ioi (0 : ℝ)) |>.tendsto
  have htop : Tendsto (u * v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact damped_norm_le hw (k + 1) ht
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv hdu hz htop
  simp only [u, v, du, dv, sub_zero, zero_sub, mul_left_comm _ (-w),
    mul_assoc, integral_const_mul] at h
  simpa only [neg_mul] using h

/-- Complex Laplace moment with the required right half-plane margin. -/
theorem laplace_moment {w : ℂ} (hw : 1 ≤ w.re) (k : ℕ) :
    (∫ t : ℝ in Ioi 0, (t : ℂ) ^ k * Complex.exp (-w * t)) =
      (k.factorial : ℂ) / w ^ (k + 1) := by
  have hw0 : w ≠ 0 := by
    intro h
    norm_num [h] at hw
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one]
    rw [integral_exp_mul_complex_Ioi (by simp; linarith)]
    simp
  | succ k ih =>
    have h := damped_step hw k
    rw [ih] at h
    apply mul_left_cancel₀ (neg_ne_zero.mpr hw0)
    rw [h, Nat.factorial_succ, Nat.cast_mul, pow_succ w (k + 1)]
    field_simp

/-- The walk's complex argument, with X the squared distance and S the signed area. -/
def phase (X S : ℝ) : ℂ := (X : ℂ) + 4 * Complex.I * S

@[simp] lemma phase_re (X S : ℝ) : (phase X S).re = X := by simp [phase]

/-- Integrand before scale averaging. -/
def walkKernel (k : ℕ) (X S t : ℝ) : ℝ :=
  ((t : ℂ) ^ k * Complex.exp (-(phase X S) * t)).re

/-- Rational statistic, averaged over the geometric walk in the manuscript. -/
def walkValue (k : ℕ) (X S : ℝ) : ℝ :=
  (((1 + phase X S) ^ (k + 1))⁻¹).re

private lemma walkKernel_bound (k : ℕ) {X S t : ℝ} (hx : 0 ≤ X) (ht : 0 ≤ t) :
    ‖walkKernel k X S t‖ ≤ t ^ k := by
  rw [walkKernel, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht, Complex.norm_exp]
  refine mul_le_of_le_one_right (pow_nonneg ht _) (Real.exp_le_one_iff.mpr ?_)
  rw [Complex.re_mul_ofReal, Complex.neg_re, phase_re]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) ht

/-- Evaluate the oscillatory scale integral for a fixed walk. -/
theorem scale_integral_walk (k : ℕ) {X : ℝ} (hx : 0 ≤ X) (S : ℝ) :
    (∫ t, walkKernel k X S t ∂scaleLaw) = (k.factorial : ℝ) * walkValue k X S := by
  have hw : 1 ≤ (1 + phase X S).re := by simpa using hx
  have ht (t : ℝ) : Real.exp (-t) * walkKernel k X S t =
      ((t : ℂ) ^ k * Complex.exp (-(1 + phase X S) * t)).re := by
    rw [walkKernel, ← Complex.re_ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      mul_left_comm, ← Complex.exp_add]
    congr 3
    ring
  rw [scaleLaw_integral]
  simp only [ht]
  have h := integral_re (damped_integrable hw k).integrable
  simp only [RCLike.re_to_complex, laplace_moment hw] at h
  rw [h, div_eq_mul_inv, ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  rfl

private lemma scale_positive : ∀ᵐ t ∂scaleLaw, 0 < t := by
  unfold scaleLaw
  exact (ae_restrict_mem measurableSet_Ioi).filter_mono
    (withDensity_absolutelyContinuous _ _).ae_le

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {X S : Ω → ℝ}

private lemma walk_integrable (k : ℕ) (hx : Measurable X) (hs : Measurable S)
    (hX : ∀ᵐ ω ∂ν, 0 ≤ X ω) :
    Integrable (fun p : ℝ × Ω => walkKernel k (X p.2) (S p.2) p.1) (scaleLaw.prod ν) := by
  refine ((scaleLaw_integrable_pow k).comp_fst ν).mono' ?_ ?_
  · unfold walkKernel phase
    fun_prop
  · filter_upwards [Measure.quasiMeasurePreserving_fst.ae scale_positive,
      Measure.quasiMeasurePreserving_snd.ae hX] with p ht hω
    exact walkKernel_bound k hω ht.le

/-- Integrating first in the scale or first in the walk gives the same statistic.
No area or diameter cutoffs are imposed on the walk. -/
theorem averaged_walk (k : ℕ) (hx : Measurable X) (hs : Measurable S)
    (hX : ∀ᵐ ω ∂ν, 0 ≤ X ω) :
    (∫ t, ∫ ω, walkKernel k (X ω) (S ω) t ∂ν ∂scaleLaw) / k.factorial =
      ∫ ω, walkValue k (X ω) (S ω) ∂ν := by
  have hi := walk_integrable k hx hs hX
  rw [integral_integral_swap (f := fun t ω => walkKernel k (X ω) (S ω) t) hi]
  have h : (∫ ω, ∫ t, walkKernel k (X ω) (S ω) t ∂scaleLaw ∂ν) =
      ∫ ω, (k.factorial : ℝ) * walkValue k (X ω) (S ω) ∂ν := by
    apply integral_congr_ae
    filter_upwards [hX] with ω hω
    exact scale_integral_walk k hω _
  rw [h, integral_const_mul, mul_div_cancel_left₀ _ (by positivity)]

lemma walkValue_integrable (k : ℕ) (hx : Measurable X) (hs : Measurable S)
    (hX : ∀ᵐ ω ∂ν, 0 ≤ X ω) : Integrable (fun ω => walkValue k (X ω) (S ω)) ν := by
  apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr
    (show (k.factorial : ℝ) ≠ 0 by positivity)) _).mp
  apply (walk_integrable k hx hs hX).integral_prod_right.congr
  filter_upwards [hX] with ω hω
  exact scale_integral_walk k hω _

/-- A single step encloses zero area, so the first coefficient is strictly positive. -/
theorem first_walk_pos (hx : Measurable X) (hs : Measurable S)
    (hX : ∀ᵐ ω ∂ν, 0 ≤ X ω) (hS : ∀ᵐ ω ∂ν, S ω = 0) :
    0 < ∫ ω, walkValue 1 (X ω) (S ω) ∂ν := by
  have hpos : ∀ᵐ ω ∂ν, 0 < walkValue 1 (X ω) (S ω) := by
    filter_upwards [hX, hS] with ω hx' hs'
    have hreal : walkValue 1 (X ω) (S ω) = ((1 + X ω) ^ 2)⁻¹ := by
      rw [walkValue, phase, hs', Complex.ofReal_zero, mul_zero, add_zero, ← Complex.ofReal_one,
        ← Complex.ofReal_add, ← Complex.ofReal_pow, ← Complex.ofReal_inv, Complex.ofReal_re]
    rw [hreal]
    positivity
  rw [integral_pos_iff_support_of_nonneg_ae (hpos.mono fun _ h => h.le)
    (walkValue_integrable 1 hx hs hX)]
  have hfull : Function.support (fun ω => walkValue 1 (X ω) (S ω)) =ᵐ[ν] Set.univ := by
    filter_upwards [hpos] with ω h
    exact ⟨fun _ => Set.mem_univ _, fun _ => h.ne'⟩
  rw [measure_congr hfull, measure_univ]
  exact zero_lt_one

/-- Convert the scale-averaged physical moment into the geometric coefficient.
The input is the oscillatory integral, before evaluating the scale average. -/
theorem coefficient_eq_walk {μ : Measure ℝ} (k : ℕ) (hx : Measurable X) (hs : Measurable S)
    (hX : ∀ᵐ ω ∂ν, 0 ≤ X ω)
    (hm : (∫ x, x ^ k ∂μ) = ∫ t, ∫ ω, walkKernel k (X ω) (S ω) t ∂ν ∂scaleLaw) :
    coefficient μ k = ∫ ω, walkValue k (X ω) (S ω) ∂ν := by
  rw [coefficient, hm, averaged_walk k hx hs hX]

/-- The walk moment formula at one step supplies exactly the sign input to
`MomentBound.statistic_pos`, including the endpoint n = 1. -/
theorem statistic_pos_of_walk {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : MomentBound μ) (hx : Measurable X) (hs : Measurable S)
    (hX : ∀ᵐ ω ∂ν, 0 ≤ X ω) (hS : ∀ᵐ ω ∂ν, S ω = 0)
    (hm : (∫ x, x ∂μ) = ∫ t, ∫ ω, walkKernel 1 (X ω) (S ω) t ∂ν ∂scaleLaw)
    {n : ℕ} (hn : 0 < n) : 0 < statistic μ n := by
  have hpos := first_walk_pos hx hs hX hS
  rw [← averaged_walk 1 hx hs hX, ← hm] at hpos
  apply h.statistic_pos hn
  simpa using hpos.le

#print axioms laplace_moment
#print axioms scale_integral_walk
#print axioms averaged_walk
#print axioms first_walk_pos
#print axioms coefficient_eq_walk
#print axioms statistic_pos_of_walk

end Wigner.Walk
