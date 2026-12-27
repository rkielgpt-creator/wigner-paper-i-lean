module
public import CoherentTaylor

@[expose] public section

/-! Angular measurability of the Taylor coefficients and cancellation on a collar.
Difference quotients use the original real symbol and its finite Taylor polynomials. -/
noncomputable section
namespace Wigner.Oval
open Real MeasureTheory Set Filter Topology Wigner.Fock Wigner.Strip.Interior

variable {d M : ℝ} {z : ℂ} {a : ℝ → ℕ → ℂ} {j : ℝ × ℝ → ℝ}

private def stepSize (k : ℕ) : ℝ := 1 / ((k:ℝ)+1)

private theorem stepSize_pos (k : ℕ) : 0 < stepSize k := by
  unfold stepSize
  positivity

private theorem stepSize_zero : Tendsto stepSize atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private def remainderQuotient (z : ℂ) (j : ℝ × ℝ → ℝ) (a : ℝ → ℕ → ℂ)
    (n k : ℕ) (t u : ℝ) : ℂ :=
  let x := lineProjection t z + stepSize k * u
  ((j (t,x):ℂ) - ridgeTaylor z a n (t,x)) / (stepSize k:ℂ)^n

variable (hd : 0 < d) (hb : ∀ p, |j p| ≤ M)
    (hcoeff : ∀ t n, ‖a t n‖ ≤ M / d^n)
    (hsum : ∀ t x, |x - lineProjection t z| < d →
      HasSum (fun n => a t n * ((x - lineProjection t z : ℝ):ℂ)^n) (j (t,x) : ℂ))

include hd hb hcoeff hsum in
private theorem remainderQuotient_limit (n : ℕ) (t u : ℝ) :
    Tendsto (fun k => remainderQuotient z j a n k t u) atTop (𝓝 (a t n * (u:ℂ)^n)) := by
  let C := 2*M*(((n+1 : ℕ):ℝ)+1)*(2*|u|/d)^(n+1)
  have hlim : Tendsto (fun k => C * stepSize k) atTop (𝓝 0) := by
    simpa only [mul_zero] using stepSize_zero.const_mul C
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_ hlim)
  intro k
  let r := stepSize k
  have hr : 0 < r := stepSize_pos k
  let x := lineProjection t z + r * u
  have hx : x - lineProjection t z = r*u := add_sub_cancel_left _ _
  have he : remainderQuotient z j a n k t u - a t n * (u:ℂ)^n =
      ((j (t,x):ℂ) - ridgeTaylor z a (n+1) (t,x)) / (r:ℂ)^n := by
    change ((j (t,x):ℂ) - ridgeTaylor z a n (t,x)) / (r:ℂ)^n - _ = _
    simp only [ridgeTaylor, Finset.sum_range_succ, hx, Complex.ofReal_mul, mul_pow]
    have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    field_simp
    ring
  rw [he, norm_div, norm_pow, Complex.norm_of_nonneg hr.le]
  apply (div_le_iff₀ (by positivity)).mpr
  refine (ridgeTaylor_error hd hb hcoeff hsum (n+1) t x).trans_eq ?_
  change _ = C * r * r^n
  unfold C
  rw [hx, abs_mul, abs_of_pos hr, show 2*(r*|u|)/d = (2*|u|/d)*r by ring, mul_pow,
    pow_succ r]
  ring

include hd hb hcoeff hsum in
/-- Measurability needs no angular derivatives and no measurable choice of charts. -/
theorem ridgeTaylor_coeff_measurable (hj : Measurable j) (n : ℕ) :
    Measurable (fun t => a t n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let F := fun k t => remainderQuotient z j a n k t 1
    have hm (k : ℕ) : Measurable (F k) := by
      let x := fun t => lineProjection t z + stepSize k * 1
      have hx : Continuous x := by unfold x lineProjection; fun_prop
      have hp : Measurable (fun t => ridgeTaylor z a n (t,x t)) := by
        apply Finset.measurable_sum
        intro i hi
        have hc : Continuous (fun t => ((x t - lineProjection t z : ℝ) : ℂ)) := by
          unfold lineProjection
          fun_prop
        exact (ih i (Finset.mem_range.mp hi)).mul (hc.measurable.pow_const i)
      exact ((Complex.continuous_ofReal.measurable.comp
        (hj.comp (measurable_id.prodMk hx.measurable))).sub hp).div_const _
    apply measurable_of_tendsto_metrizable hm
    apply tendsto_pi_nhds.mpr
    intro t
    simpa only [F, Complex.ofReal_one, one_pow, mul_one] using
      remainderQuotient_limit hd hb hcoeff hsum n t 1

private theorem angle_measurable {G : ℝ × ℝ → ℂ} (hG : Measurable G) (y : ℂ) :
    Measurable (fun t => G (t,lineProjection t y)) := by
  have hc : Continuous (fun t => (t,lineProjection t y)) := by unfold lineProjection; fun_prop
  exact hG.comp hc.measurable

private theorem projected_bound (t : ℝ) (w : ℂ) :
    |lineProjection t w - lineProjection t z| ≤ ‖w-z‖ := by
  simpa only [Real.dist_eq, dist_eq_norm, Real.norm_eq_abs] using dist_lineProjection_le t w z

private theorem mean_zero_angle {y : ℂ} (hy : (meanRidge j y).re = 0) :
    (∫ t in Ioo (-π) π, (j (t,lineProjection t y):ℂ)) = 0 := by
  unfold meanRidge at hy
  rw [integral_complex_ofReal, show (2*(π:ℂ))⁻¹ = ↑((2*π:ℝ)⁻¹) by push_cast; rfl,
    ← Complex.ofReal_mul, Complex.ofReal_re] at hy
  rw [integral_complex_ofReal, (mul_eq_zero.mp hy).resolve_left (by positivity), Complex.ofReal_zero]

include hd hb hcoeff hsum in
/-- Vanishing of the mean on a neighborhood forces each finite Taylor sum to
cancel on the entire plane. Integrate the normalized residuals using the
global remainder bound, then take their limit to isolate the next coefficient. -/
theorem ridgeTaylor_mean_zero (hj : Measurable j)
    (hz : ∀ᶠ y in 𝓝 z, (meanRidge j y).re = 0) (l : ℕ) (w : ℂ) :
    (∫ t in Ioo (-π) π, ridgeTaylor z a l (t,lineProjection t w)) = 0 := by
  let μ := volume.restrict (Ioo (-π) π)
  let J := fun (y : ℂ) t => (j (t,lineProjection t y):ℂ)
  let T := fun (n : ℕ) (y : ℂ) t => ridgeTaylor z a n (t,lineProjection t y)
  let H := fun (n : ℕ) (y : ℂ) t =>
    a t n * ((lineProjection t y - lineProjection t z : ℝ):ℂ)^n
  have ha := ridgeTaylor_coeff_measurable hd hb hcoeff hsum hj
  have hiJ (y : ℂ) : Integrable (J y) μ := by
    refine (integrable_const M).mono'
      (angle_measurable (Complex.continuous_ofReal.measurable.comp hj) y).aestronglyMeasurable ?_
    filter_upwards with t
    change ‖(j (t,lineProjection t y) : ℂ)‖ ≤ M
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hb _
  have hiH (n : ℕ) (y : ℂ) : Integrable (H n y) μ := by
    have hu : Measurable (H n y) := by
      have hc : Continuous (fun t => ((lineProjection t y - lineProjection t z : ℝ):ℂ)) := by
        unfold lineProjection
        fun_prop
      exact (ha n).mul (hc.measurable.pow_const n)
    refine (integrable_const (M/d^n * ‖y-z‖^n)).mono' hu.aestronglyMeasurable ?_
    filter_upwards with t
    unfold H
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hcoeff t n) (pow_le_pow_left₀ (abs_nonneg _) (projected_bound t y) n)
      (by positivity) ((norm_nonneg _).trans (hcoeff t n))
  have hiT (n : ℕ) (y : ℂ) : Integrable (T n y) μ :=
    integrable_finsetSum (Finset.range n) (f := fun m => H m y) (fun m _ => hiH m y)
  have hM := (abs_nonneg _).trans (hb (0,0))
  change (∫ t, T l w t ∂μ) = 0
  induction l generalizing w with
  | zero => simp [T, ridgeTaylor]
  | succ n ih =>
    let y := fun k => z + stepSize k • (w-z)
    have hy : Tendsto y atTop (𝓝 z) := by
      simpa only [zero_smul, add_zero] using
        (tendsto_const_nhds (x := z)).add (stepSize_zero.smul (tendsto_const_nhds (x := w-z)))
    have hx (k : ℕ) (t : ℝ) : lineProjection t (y k) =
        lineProjection t z + stepSize k * (lineProjection t w - lineProjection t z) := by
      simp [y, lineProjection, Complex.real_smul]
      ring
    let Q := fun k t => (J (y k) t - T n (y k) t) / (stepSize k : ℂ)^n
    let C := 2*M*((n:ℝ)+1)*(2*‖w-z‖/d)^n
    have hQ (k : ℕ) : AEStronglyMeasurable (Q k) μ :=
      (((hiJ (y k)).sub' (hiT n (y k))).div_const _).aestronglyMeasurable
    have hbound (k : ℕ) (t : ℝ) : ‖Q k t‖ ≤ C := by
      have hr := stepSize_pos k
      unfold Q J T
      rw [norm_div, norm_pow, Complex.norm_of_nonneg hr.le, div_le_iff₀ (by positivity)]
      refine (ridgeTaylor_error hd hb hcoeff hsum n t (lineProjection t (y k))).trans ?_
      rw [hx, add_sub_cancel_left, abs_mul, abs_of_pos hr]
      unfold C
      rw [mul_assoc (2*M*((n:ℝ)+1)) ((2*‖w-z‖/d)^n), ← mul_pow]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_left₀ (by positivity)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (by nlinarith [mul_le_mul_of_nonneg_left (projected_bound (z := z) t w) hr.le]) hd.le
    have hlim (t : ℝ) : Tendsto (fun k => Q k t) atTop (𝓝 (H n w t)) := by
      simp only [Q, J, T, hx]
      exact remainderQuotient_limit hd hb hcoeff hsum n t _
    have hconv := tendsto_integral_of_dominated_convergence (fun _ => C) hQ
      (integrable_const _) (fun k => Eventually.of_forall (hbound k)) (Eventually.of_forall hlim)
    have hzero : (∫ t, H n w t ∂μ) = 0 := by
      apply tendsto_nhds_unique_of_eventuallyEq hconv tendsto_const_nhds
      filter_upwards [hy.eventually hz] with k hk
      have hJ : (∫ t, J (y k) t ∂μ) = 0 := mean_zero_angle hk
      unfold Q
      rw [integral_div, integral_sub (hiJ _) (hiT _ _), hJ, ih, sub_zero, zero_div]
    have hstep (t : ℝ) : T (n+1) w t = T n w t + H n w t := by
      simp only [T, H, ridgeTaylor, Finset.sum_range_succ]
    simp_rw [hstep]
    rw [integral_add (hiT n w) (hiH n w), ih, hzero, add_zero]

#print axioms ridgeTaylor_coeff_measurable
#print axioms ridgeTaylor_mean_zero
end Wigner.Oval
