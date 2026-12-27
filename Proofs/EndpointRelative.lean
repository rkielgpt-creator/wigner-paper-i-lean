module
public import RealEndpoint

@[expose] public section

/-!
# Relative asymptotics of the two endpoint integrals

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of the bounded planar team's
`strip.tex` at 735b4bc4, lines 337-355, using Account 5's `RealEndpoint`. The same logarithmic
estimate covers the vacuum (power zero) and the radial weight with Jacobian
(power `k+1`). The signed real projection uses the exact cosine square integral.
-/

noncomputable section
namespace Wigner.Strip.Endpoint
open Filter Topology Real MeasureTheory intervalIntegral

theorem mul_amplitude_tendsto :
    Tendsto (fun k : ℕ => (k : ℝ) * amplitude k) atTop (𝓝 0) := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one 2
    (show (0:ℝ) ≤ 2⁻¹ by norm_num) (by norm_num)
  have hsqrt : Tendsto (fun k : ℕ => √((k:ℝ)^2 * (2⁻¹:ℝ)^k)) atTop (𝓝 0) := by
    simpa using ht.sqrt
  refine squeeze_zero' ?_ ?_ hsqrt
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact mul_nonneg (Nat.cast_nonneg k) (amplitude_pos hk).le
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have hs := Real.one_le_sqrt.mpr (show (1:ℝ) ≤ k by exact_mod_cast hk)
    have hd : amplitude k ^ 2 ≤ (2⁻¹:ℝ)^k := by
      unfold amplitude
      rw [Real.sq_sqrt (by positivity), inv_pow, ← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left (by positivity) hs)
    have hz := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hd (sq_nonneg (k:ℝ)))
    rw [← mul_pow, Real.sqrt_sq (mul_nonneg (Nat.cast_nonneg k) (amplitude_pos hk).le)] at hz
    exact hz

private theorem radius_range {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    radius k t ∈ Set.Icc (1 - amplitude k) (1 + amplitude k) := by
  have hd := amplitude_pos hk
  unfold radius
  exact ⟨by nlinarith [neg_one_le_cos (k*t)], by nlinarith [cos_le_one (k*t)]⟩

/-- Uniform error on the full annulus, including both endpoints of each oriented segment. -/
theorem shell_relative_bound {k m : ℕ} (hk : 1 ≤ k) (h : (k:ℝ) * amplitude k ≤ 1/16)
    (hm : m ≤ k + 1) {r : ℝ} (hr : r ∈ Set.Icc (1 - amplitude k) (1 + amplitude k)) :
    |exp (-(k:ℝ) * r^2) * r^m - exp (-(k:ℝ))| ≤
      14 * ((k:ℝ) * amplitude k) * exp (-(k:ℝ)) := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hm' : (m:ℝ) ≤ 2*k := by
    have : (m:ℝ) ≤ k+1 := by exact_mod_cast hm
    linarith
  have hd := amplitude_pos hk
  have hδ : amplitude k ≤ 1/16 := by nlinarith
  obtain ⟨lo, hi⟩ := hr
  have hp : 0 < r := by linarith
  have hl : |log r| ≤ 2 * amplitude k := by
    have hi' : r⁻¹ ≤ 1 + 2 * amplitude k := by
      rw [inv_eq_one_div, div_le_iff₀ hp]
      nlinarith [mul_le_mul_of_nonneg_left lo hd.le]
    exact abs_le.mpr ⟨by linarith [one_sub_inv_le_log_of_pos hp],
      by linarith [log_le_sub_one_of_pos hp]⟩
  have hs : |1 - r^2| ≤ 3 * amplitude k := by
    exact abs_le.mpr ⟨by nlinarith, by nlinarith [sq_nonneg (r-1)]⟩
  let u := (k:ℝ) * (1 - r^2) + (m:ℝ) * log r
  have hu : |u| ≤ 7 * ((k:ℝ) * amplitude k) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg k),
      abs_of_nonneg (show 0 ≤ (m:ℝ) by positivity)]
    have ha := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg k)
    have hb := mul_le_mul hm' hl (abs_nonneg _) (by positivity)
    linarith
  have he := Real.abs_exp_sub_one_le (show |u| ≤ 1 by linarith)
  have hid : exp (-(k:ℝ) * r^2) * r^m - exp (-(k:ℝ)) = (exp u - 1) * exp (-(k:ℝ)) := by
    rw [sub_mul, one_mul, ← Real.exp_add,
      show u + -(k:ℝ) = -(k:ℝ) * r^2 + (m:ℝ) * log r by unfold u; ring,
      Real.exp_add, Real.exp_natCast_mul, Real.exp_log hp]
  rw [hid, abs_mul, abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le

private theorem average_error {f g : ℝ → ℝ} {a b ε : ℝ}
    (hf : Continuous f) (hg : Continuous g) (ha : 0 < a) (hb : 0 < b)
    (harea : (∫ t in 0..2*π, g t) = b)
    (h : ∀ t, |f t - a * g t| ≤ ε * a * g t) :
    |(∫ t in 0..2*π, f t) / b / a - 1| ≤ ε := by
  have hi := intervalIntegral.norm_integral_le_of_norm_le
    (f := fun t => f t - a * g t) (g := fun t => ε * a * g t) (μ := volume)
    (show (0:ℝ) ≤ 2*π by positivity)
    (Eventually.of_forall fun t _ => by simpa only [Real.norm_eq_abs] using h t)
    ((continuous_const.mul hg).intervalIntegrable _ _)
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub (g := fun t => a * g t) (hf.intervalIntegrable _ _)
      ((continuous_const.mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, harea] at hi
  rw [show (∫ t in 0..2*π, f t) / b / a - 1 =
      ((∫ t in 0..2*π, f t) - a * b) / (a * b) by field_simp,
    abs_div, abs_of_pos (mul_pos ha hb), div_le_iff₀ (mul_pos ha hb), ← mul_assoc]
  exact hi

private theorem tendsto_of_error {f : ℕ → ℝ}
    (h : ∀ k : ℕ, 1 ≤ k → (k:ℝ) * amplitude k ≤ 1/16 →
      |f k - 1| ≤ 14 * ((k:ℝ) * amplitude k)) :
    Tendsto f atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun k : ℕ => 14 * ((k:ℝ) * amplitude k)) atTop (𝓝 0) := by
    simpa using mul_amplitude_tendsto.const_mul 14
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop 1, small] with k hk hs
  simpa only [Real.norm_eq_abs] using h k hk hs

theorem vacuum_relative :
    Tendsto (fun k : ℕ => vacuum k / Real.exp (-(k:ℝ))) atTop (𝓝 1) := by
  apply tendsto_of_error
  intro k hk hs
  unfold vacuum
  apply average_error (g := fun _ => 1) (by unfold radius; fun_prop) continuous_const
    (exp_pos _) (by positivity)
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  · intro t
    simpa only [pow_zero, mul_one] using
      shell_relative_bound hk hs (Nat.zero_le _) (radius_range hk t)

private theorem weight_continuous (k : ℕ) : Continuous (weight k) := by
  unfold weight
  fun_prop

/-- Taking the norm of the oriented integral accounts for either sign of the cosine. -/
theorem projection_error {k : ℕ} (hk : 1 ≤ k) (hs : (k:ℝ) * amplitude k ≤ 1/16) (t : ℝ) :
    |projection k t - amplitude k * exp (-(k:ℝ)) * cos (k*t)^2| ≤
      14 * ((k:ℝ) * amplitude k) * (amplitude k * exp (-(k:ℝ))) * cos (k*t)^2 := by
  have hd := amplitude_pos hk
  have hr := Set.uIcc_subset_Icc
    (show (1:ℝ) ∈ Set.Icc (1 - amplitude k) (1 + amplitude k) from ⟨by linarith, by linarith⟩)
    (radius_range hk t)
  have hu := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun r => weight k r - exp (-(k:ℝ))) (a := 1) (b := radius k t)
    (C := 14 * ((k:ℝ) * amplitude k) * exp (-(k:ℝ))) (fun r h => by
      rw [Real.norm_eq_abs]
      exact shell_relative_bound hk hs le_rfl (hr (Set.uIoc_subset_uIcc h)))
  rw [Real.norm_eq_abs, intervalIntegral.integral_sub ((weight_continuous k).intervalIntegrable _ _)
    ((continuous_const (y := exp (-(k:ℝ)))).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul,
    show radius k t - 1 = amplitude k * cos (k*t) by unfold radius; ring,
    abs_mul, abs_of_pos hd] at hu
  calc
    _ = |cos (k*t)| * |(∫ r in 1..radius k t, weight k r) -
        amplitude k * cos (k*t) * exp (-(k:ℝ))| := by
      rw [← abs_mul]
      unfold projection
      congr 1
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hu (abs_nonneg (cos (k*t)))).trans_eq (by
      rw [← sq_abs (cos (k*t))]
      ring)

theorem projection_relative :
    Tendsto (fun k : ℕ => meanProjection k / (amplitude k * Real.exp (-(k:ℝ)))) atTop (𝓝 1) := by
  apply tendsto_of_error
  intro k hk hs
  have hi := continuous_primitive (μ := volume)
    (fun a b => (weight_continuous k).intervalIntegrable a b) 1
  have hp : Continuous (projection k) := by
    unfold projection
    exact (show Continuous (fun t : ℝ => cos (k*t)) by fun_prop).mul
      (hi.comp (show Continuous (radius k) by unfold radius; fun_prop))
  unfold meanProjection
  exact average_error hp (g := fun t => cos (k*t)^2) (by fun_prop)
    (mul_pos (amplitude_pos hk) (exp_pos _)) pi_pos (angle_sq hk) (projection_error hk hs)

#print axioms mul_amplitude_tendsto
#print axioms shell_relative_bound
#print axioms projection_error
#print axioms vacuum_relative
#print axioms projection_relative
end Wigner.Strip.Endpoint
