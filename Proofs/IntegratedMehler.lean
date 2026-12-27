module
public import MehlerSeries

@[expose] public section
/-! Integrated Mehler and the exact L² norm of every planar generating coefficient. -/

noncomputable section
namespace Wigner.Fock
open Real MeasureTheory Filter Topology Set

private theorem at_zero {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (h : ∀ x : ℝ, 0 < x → x < 1 → HasSum (fun n => x^n * f n) (c/(1-x))) :
    f 0 = c := by
  have hc : ContinuousOn (fun x : ℝ => ∑' n : ℕ, x^n * f n) (Icc 0 (1/2)) := by
    apply continuousOn_tsum (f:=fun n (x:ℝ) => x^n * f n)
      (fun n => by fun_prop) (h (1/2) (by norm_num) (by norm_num)).summable
    intro n x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hx.1 _) (hf _))]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.1 hx.2 n) (hf n)
  have ht : Tendsto (fun x : ℝ => ∑' n : ℕ, x^n * f n) (𝓝[>] 0) (𝓝 (f 0)) := by
    have hm : Icc (0:ℝ) (1/2) ∈ 𝓝[>] 0 := Icc_mem_nhdsGT (by norm_num)
    have hv := (hc 0 ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin hm
    simpa only [ContinuousWithinAt, tsum_eq_single 0 (f:=fun n : ℕ => (0:ℝ)^n * f n)
      (fun n hn => by simp [zero_pow hn]), pow_zero, one_mul] using hv
  have hh : Tendsto (fun x : ℝ => c/(1-x)) (𝓝[>] 0) (𝓝 c) := by
    simpa [ContinuousWithinAt] using (show ContinuousAt (fun x : ℝ => c/(1-x)) 0 by fun_prop (disch:=norm_num)).continuousWithinAt
      (s:=Ioi 0)
  apply tendsto_nhds_unique_of_eventuallyEq ht hh
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ) < 1 by norm_num))]
    with x hx hx'
  exact (h x hx hx').tsum_eq

private theorem coeff_const {f : ℕ → ℝ} {c : ℝ}
    (hf : ∀ n, 0 ≤ f n)
    (h : ∀ x : ℝ, 0 < x → x < 1 → HasSum (fun n => x^n * f n) (c/(1-x)))
    (n : ℕ) : f n = c := by
  induction n generalizing f with
  | zero => exact at_zero hf h
  | succ n ih =>
    apply ih (f:=fun m => f (m+1)) (fun _ => hf _)
    intro x hx hx'
    have ht := ((hasSum_nat_add_iff' 1).mpr (h x hx hx')).div_const x
    rw [Finset.sum_range_one, pow_zero, one_mul, at_zero hf h,
      show (c/(1-x)-c)/x = c/(1-x) by
        have : 0 < 1-x := by linarith
        field_simp
        ring] at ht
    apply ht.congr_fun
    intro i
    simp only [pow_succ]
    field_simp

private theorem grid_const {a : ℕ → ℕ → ℝ} {c : ℝ} (ha : ∀ i j, 0 ≤ a i j)
    (h : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
      HasSum (fun p : ℕ × ℕ => x^p.1 * y^p.2 * a p.1 p.2) (c/(1-y)/(1-x)))
    (n m : ℕ) : a n m = c := by
  apply coeff_const (ha n) _ m
  intro y hy hy'
  have col (x : ℝ) (hx : 0 < x) (hx' : x < 1) (i : ℕ) :
      Summable (fun j => y^j * a i j) := by
    have ht := ((h x y hx hx' hy hy').summable.comp_injective
      (Prod.mk_right_injective i)).div_const (x^i)
    apply ht.congr
    intro j
    simp only [Function.comp_apply]
    field_simp
  have hc : (∑' j, y^j * a n j) = c / (1-y) := by
    apply coeff_const (f:=fun i => ∑' j, y^j * a i j)
      (fun i => tsum_nonneg (fun j => mul_nonneg (pow_nonneg hy.le _) (ha i j))) _ n
    intro x hx hx'
    apply (h x y hx hx' hy hy').prod_fiberwise
    intro i
    exact ((col x hx hx' i).hasSum.mul_left (x^i)).congr_fun (fun j => by simp [mul_assoc])
  rw [← hc]
  exact (col (1/2) (by norm_num) (by norm_num) n).hasSum

theorem cross_continuous (h : ℝ) (n m : ℕ) : Continuous (fun z => cross h z n m) := by
  let f := fun (z : ℂ) (t : ℝ) => (circleMap 0 1 t ^ n)⁻¹ • column (phase h z) m (circleMap 0 1 t)
  have hf : Continuous (Function.uncurry f) := by
    have hc : Continuous (fun p : ℂ × ℝ => circleMap 0 1 p.2) :=
      (continuous_circleMap 0 1).comp continuous_snd
    have hi : Continuous (fun p : ℂ × ℝ => (circleMap 0 1 p.2 ^ n)⁻¹) :=
      (hc.pow n).inv₀ (fun _ => pow_ne_zero _ (circleMap_ne_center (by norm_num)))
    exact hi.smul (show Continuous (fun p : ℂ × ℝ =>
      column (phase h p.1) m (circleMap 0 1 p.2)) by unfold column phase; fun_prop)
  have he : (fun z : ℂ => coeff (column (phase h z) m) n) =
      (fun z => (2 * π)⁻¹ • ∫ t in 0..2*π, f z t) := by
    funext z
    rw [← coeff_circle (column_entire (phase h z) m) n (show (0:ℝ) < 1 by norm_num)]
    rfl
  unfold cross
  exact continuous_const.mul (show Continuous (fun z : ℂ => coeff (column (phase h z) m) n) by
    rw [he]
    exact (continuous_const (y:=(2*π)⁻¹)).smul
      (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (μ:=volume) (f:=f) hf 0 (2*π)))

/-- Squared norm with planar measure and the physical h normalization. -/
theorem cross_L2 {h : ℝ} (hh : 0 < h) (n m : ℕ) :
    (∫ z : ℂ, ‖cross h z n m‖ ^ 2) = 1 / (2*π*h) := by
  apply grid_const (a:=fun i j => ∫ z : ℂ, ‖cross h z i j‖ ^ 2)
    (fun _ _ => integral_nonneg (fun _ => sq_nonneg _)) _ n m
  intro x y hx hx' hy hy'
  have hx0 : 0 < 1-x := sub_pos.mpr hx'
  have hy0 : 0 < 1-y := sub_pos.mpr hy'
  have hxy : x*y < 1 := by nlinarith
  have hxy0 : 0 < 1-x*y := sub_pos.mpr hxy
  let a := (2/h) * ((1-x)*(1-y)/(1-x*y))
  have ha : 0 < a := by unfold a; positivity
  let g := fun z : ℂ => exp (-a * ‖z‖^2) / ((π*h)^2 * (1-x*y))
  let F := fun (p : ℕ × ℕ) (z : ℂ) => x^p.1 * y^p.2 * ‖cross h z p.1 p.2‖^2
  have he (z) : HasSum (fun p => F p z) (g z) := by
    unfold g a F
    rw [show -(2/h*((1-x)*(1-y)/(1-x*y))) * ‖z‖^2 =
      -(2*‖z‖^2/h) * ((1-x)*(1-y)/(1-x*y)) by ring]
    exact cross_mehler_series hx hy.le hxy hh z
  have hi : (∫ z, g z) = 1/(2*π*h)/(1-y)/(1-x) := by
    have hp : (∫ z : ℂ, exp (-a * ‖z‖ ^ 2)) = π / a := by
      simpa using translated_gaussian ha 0
    unfold g
    rw [integral_div, hp]
    unfold a
    field_simp


  have hint : Integrable g := by
    by_contra hn
    have : 0 < ∫ z, g z := by rw [hi]; positivity
    exact this.ne' (integral_undef hn)
  have H : HasSum (fun p => ∫ z, F p z) (∫ z, g z) := by
    apply MeasureTheory.hasSum_integral_of_dominated_convergence F
    · intro p
      exact (continuous_const.mul ((cross_continuous h p.1 p.2).norm.pow 2) :
        Continuous (F p)).aestronglyMeasurable
    · intro p
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ F p z by unfold F; positivity)]
    · filter_upwards with z
      exact (he z).summable
    · apply hint.congr
      filter_upwards with z
      exact (he z).tsum_eq.symm
    · filter_upwards with z
      exact he z
  rw [hi] at H
  apply H.congr_fun
  intro p
  unfold F
  rw [integral_const_mul]

#print axioms cross_continuous
#print axioms cross_L2
end Wigner.Fock

