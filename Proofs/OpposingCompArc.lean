module
public import OpposingLowBlockFamily

@[expose] public section

noncomputable section
namespace Flandrin.OpposingTemporal.Stationary.Low.Comparable
open MeasureTheory Real Set Wigner.Opposing.Tube Local
open Flandrin.OpposingTemporal Flandrin.OpposingShell Flandrin.OpposingCutoff
open scoped ContDiff Interval Topology ComplexConjugate InnerProductSpace

variable {n κ C u : ℝ} {F A : ℝ → ℂ}

theorem sin_arc (hu : 0 < u) {x : ℝ} (hx : x ∈ Icc u (π-u)) : u/2 ≤ sin x := by
  have h : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).2 (by linarith [pi_le_four])
  by_cases ht : x ≤ π/2
  · exact (show u/2 ≤ 2/π * x by nlinarith [hx.1]).trans (mul_le_sin (hu.le.trans hx.1) ht)
  · rw [← sin_pi_sub]
    have ha : u ≤ π-x := by linarith [hx.2]
    exact (show u/2 ≤ 2/π * (π-x) by nlinarith).trans (mul_le_sin (hu.le.trans ha) (by linarith))

def err (n x : ℝ) (a : ℂ) :=
  ((n:ℂ)*Complex.I*a)/(sin x:ℂ) + a*(cos x:ℂ)/(sin x:ℂ)^2

theorem err_bound (hu : 0 < u) (hu' : u ≤ 1) (hn : 1 ≤ n)
    {x : ℝ} (hx : x ∈ Icc u (π-u)) {a : ℂ} (ha : ‖a‖ ≤ C) :
    ‖err n x a‖ ≤ 6*n*C/u^2 := by
  have hs := sin_arc hu hx
  have hs' : 0 < sin x := lt_of_lt_of_le (by positivity) hs
  have hc := (norm_nonneg _).trans ha
  have hn' : 0 < n := zero_lt_one.trans_le hn
  unfold err
  refine (norm_add_le _ _).trans ?_
  simp only [norm_div,norm_mul,norm_pow,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hs',abs_of_pos hn',mul_one]
  calc
    _ ≤ n*C/(u/2)+C/(u/2)^2 := by
      exact add_le_add
        (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ha hn'.le) (by positivity) hs)
        (div_le_div₀ hc ((mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)).trans ha)
          (by positivity) (pow_le_pow_left₀ (by positivity) hs _))
    _ ≤ 6*n*C/u^2 := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left hu' (mul_nonneg hn'.le hc),
        mul_le_mul_of_nonneg_right hn hc]

theorem arc_aux (hu : 0 < u) (hu' : u ≤ 1) (hn : 1 ≤ n)
    (hF : Continuous F) (hA : Continuous A) (ha : ∀ x, ‖A x‖ ≤ C)
    (hd : ∀ x, HasDerivAt A ((κ:ℂ)*(sin x:ℂ)*F x - (n:ℂ)*Complex.I*A x) x) :
    |κ| *‖∫ x in u..π-u, F x‖ ≤ 28*n*C/u^2 := by
  have hle : u ≤ π-u := by linarith [two_le_pi]
  have hp (x : ℝ) (hx : x ∈ [[u,π-u]]) : 0 < sin x := by
    rw [uIcc_of_le hle] at hx
    exact lt_of_lt_of_le (half_pos hu) (sin_arc hu hx)
  let E x := err n x (A x)
  have he : ContinuousOn E [[u,π-u]] := by
    unfold E err
    refine ContinuousOn.add (ContinuousOn.div (by fun_prop) (by fun_prop) ?_) (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    · exact fun x hx => Complex.ofReal_ne_zero.mpr (hp x hx).ne'
    · exact fun x hx => pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (hp x hx).ne')
  have hei := he.intervalIntegrable (μ:=volume)
  have ho (x : ℝ) (hx : x ∈ [[u,π-u]]) :
      HasDerivAt (fun y => A y/(sin y:ℂ)) ((κ:ℂ)*F x - E x) x := by
    have hnz := Complex.ofReal_ne_zero.mpr (hp x hx).ne'
    convert (hd x).div (hasDerivAt_sin x).ofReal_comp hnz using 1
    unfold E err
    field_simp
    ring
  have hf : IntervalIntegrable (fun x => (κ:ℂ)*F x) volume u (π-u) := (continuous_const.mul hF : Continuous (fun x => (κ:ℂ)*F x)).intervalIntegrable (μ:=volume) u (π-u)
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt ho (hf.sub hei)
  rw [intervalIntegral.integral_sub hf hei,intervalIntegral.integral_const_mul,sub_eq_iff_eq_add] at heq
  have hb (x : ℝ) (hx : x ∈ Icc u (π-u)) : ‖A x/(sin x:ℂ)‖ ≤ 2*n*C/u^2 := by
    have hs := sin_arc hu hx
    have hC := (norm_nonneg _).trans (ha 0)
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (lt_of_lt_of_le (half_pos hu) hs)]
    refine (div_le_div₀ hC (ha x) (half_pos hu) hs).trans ?_
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hu' hC,mul_le_mul_of_nonneg_right hn hC]
  have hi : ‖∫ x in u..π-u, E x‖ ≤ 6*n*C/u^2 * |(π-u)-u| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      err_bound hu hu' hn (by rw [uIoc_of_le hle] at hx; exact Ioc_subset_Icc_self hx) (ha x)
  have hC := (norm_nonneg _).trans (ha 0)
  have hn' := zero_lt_one.trans_le hn
  have hl : |(π-u)-u| ≤ 4 := by rw [abs_of_nonneg (sub_nonneg.mpr hle)]; linarith [pi_le_four]
  rw [← Real.norm_eq_abs,← Complex.norm_real,← norm_mul,heq]
  refine (norm_add_le _ _).trans ((add_le_add
    ((norm_sub_le _ _).trans (add_le_add (hb _ ⟨hle,le_rfl⟩) (hb _ ⟨le_rfl,hle⟩)))
    (hi.trans (mul_le_mul_of_nonneg_left hl (by positivity)))).trans ?_)
  exact le_of_eq (by ring)

end Flandrin.OpposingTemporal.Stationary.Low.Comparable

