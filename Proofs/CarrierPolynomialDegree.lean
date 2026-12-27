module
public import CarrierPolynomialGrowth
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

/-!
# Vertical domination excludes every degree above two

Paper I, Theorem 3.2. A positive real rescaling isolates the leading
monomial. Two test rays suffice, one whose d-th power is one and one
whose d-th power is minus one. This avoids a separate parity argument.
-/

noncomputable section
namespace Wigner.NegativeCorrection
open Filter Topology Polynomial
open scoped Real

private theorem tendsto_scaled_eval (p : Polynomial ℂ) (z : ℂ) :
    Tendsto (fun t : ℝ => (t : ℂ)^p.natDegree * p.eval (z / t)) (𝓝[>] 0)
      (𝓝 (p.leadingCoeff * z ^ p.natDegree)) := by
  let A (t : ℝ) := ∑ i ∈ Finset.range (p.natDegree + 1),
    (t : ℂ) ^ (p.natDegree-i) * (p.coeff i * z ^ i)
  have hA : Continuous A := by unfold A; fun_prop
  have h0 : A 0 = p.leadingCoeff * z ^ p.natDegree := by
    unfold A
    rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · simp
    · intro i hi
      have hn : p.natDegree - i ≠ 0 := (Nat.sub_pos_of_lt (Finset.mem_range.mp hi)).ne'
      rw [Complex.ofReal_zero, zero_pow hn, zero_mul]
  rw [← h0]
  refine (hA.continuousWithinAt (s := Set.Ioi 0) (x := 0)).tendsto.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hne := Complex.ofReal_ne_zero.mpr (show 0 < t from ht).ne'
  unfold A
  rw [eval_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [div_pow, pow_sub₀ _ hne hle]
  ring

private theorem leadingCoeff_real (p : Polynomial ℂ)
    (hr : ∀ t : ℝ, (p.eval (t : ℂ)).im = 0) : p.leadingCoeff.im = 0 := by
  have h := Complex.continuous_im.continuousAt.tendsto.comp (tendsto_scaled_eval p 1)
  simp only [Function.comp_def] at h
  rw [one_pow, mul_one] at h
  have he : (fun t : ℝ => ((t : ℂ)^p.natDegree * p.eval (1 / (t : ℂ))).im) =
      fun _ => 0 := by
    funext t
    rw [← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_div,
      Complex.mul_im, hr, Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  exact tendsto_nhds_unique h (by rw [he]; exact tendsto_const_nhds)

private theorem leading_vertical (p : Polynomial ℂ)
    (hv : ∀ x y : ℝ, (p.eval ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤ (p.eval (x : ℂ)).re)
    (z : ℂ) : (p.leadingCoeff * z ^ p.natDegree).re ≤
        p.leadingCoeff.re * z.re ^ p.natDegree := by
  have h := Complex.continuous_re.continuousAt.tendsto.comp (tendsto_scaled_eval p (z.re : ℂ))
  simp only [Function.comp_def] at h
  rw [← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at h
  refine le_of_tendsto_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (tendsto_scaled_eval p z)) h ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have he : (↑(z.re / t) : ℂ) + ↑(z.im / t) * Complex.I = z / (t : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_div, div_mul_eq_mul_div,
      ← add_div, Complex.re_add_im]
  have hh := hv (z.re/t) (z.im/t)
  rw [he, Complex.ofReal_div] at hh
  simp only [Function.comp_apply, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  exact mul_le_mul_of_nonneg_left hh (by positivity)

private theorem root_angle {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : 0 < u) (hu' : u < π * (n : ℝ)) :
    ∃ z : ℂ, z ^ n = Complex.exp ((u : ℂ) * Complex.I) ∧ |z.re ^ n| < 1 := by
  have hnn : (0 : ℝ) < n := by exact_mod_cast hn
  let v := u / n
  have hv : 0 < v := div_pos hu hnn
  have hp : v < π := (div_lt_iff₀ hnn).mpr hu'
  refine ⟨Complex.exp ((v : ℂ)*Complex.I), ?_, ?_⟩
  · rw [← Complex.exp_natCast_mul]
    congr 1
    dsimp [v]
    push_cast
    have : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  · rw [Complex.exp_ofReal_mul_I_re, abs_pow]
    apply pow_lt_one₀ (abs_nonneg _) _ hn.ne'
    rw [abs_lt]
    exact ⟨by simpa only [Real.cos_pi] using Real.cos_lt_cos_of_nonneg_of_le_pi hv.le le_rfl hp,
      by simpa only [Real.cos_zero] using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hp.le hv⟩

theorem degree_le_two_of_vertical (p : Polynomial ℂ)
    (hr : ∀ t : ℝ, (p.eval (t : ℂ)).im = 0)
    (hv : ∀ x y : ℝ, (p.eval ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤
      (p.eval (x : ℂ)).re) : p.natDegree ≤ 2 := by
  by_contra! hd
  have hp : p ≠ 0 := by rintro rfl; simp at hd
  have hn : 0 < p.natDegree := by omega
  have hπ : 2 * π < π * (p.natDegree : ℝ) := by
    rw [mul_comm 2]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hd) Real.pi_pos
  have hlc : p.leadingCoeff.re ≠ 0 := by
    intro he
    exact (leadingCoeff_ne_zero.mpr hp) (Complex.ext he (leadingCoeff_real p hr))
  rcases lt_or_gt_of_ne hlc with hneg | hpos
  · obtain ⟨z,hz,hs⟩ := root_angle hn Real.pi_pos
      (show π < π * (p.natDegree : ℝ) by linarith [Real.pi_pos])
    have he := leading_vertical p hv z
    rw [hz, Complex.exp_pi_mul_I, mul_neg_one, Complex.neg_re] at he
    have h := mul_lt_mul_of_neg_left (abs_lt.mp hs).1 hneg
    rw [mul_neg_one] at h
    exact h.not_ge he
  · obtain ⟨z,hz,hs⟩ := root_angle hn (show 0 < 2*π by positivity) hπ
    have he := leading_vertical p hv z
    rw [hz, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
      mul_one] at he
    have h := mul_lt_mul_of_pos_left (abs_lt.mp hs).2 hpos
    rw [mul_one] at h
    exact h.not_ge he

#print axioms degree_le_two_of_vertical

theorem quadratic_of_vertical_growth {F : ℂ → ℂ}
    (hF : Differentiable ℂ F) (hr : ∀ t : ℝ, (F t).im = 0)
    (hv : ∀ x y : ℝ, (F ((x : ℂ) + (y : ℂ) * Complex.I)).re ≤ (F x).re)
    {n : ℕ} {C : ℝ} (hC : 0 < C)
    (hg : ∀ x : ℝ, (F x).re ≤ C * (1 + |x|) ^ n) :
    ∃ a b c : ℝ, 0 ≤ a ∧ ∀ x : ℝ, (F x).re = a*x^2 + b*x + c := by
  obtain ⟨p,_,rfl⟩ := polynomial_of_vertical_growth hF hv hC hg
  have hd := degree_le_two_of_vertical p hr hv
  have he (z : ℂ) : p.eval z = p.coeff 0 + p.coeff 1 * z + p.coeff 2 * z ^ 2 := by
    rw [eval_eq_sum_range' (show p.natDegree < 3 by omega)]
    simp [Finset.sum_range_succ]
  refine ⟨(p.coeff 2).re, (p.coeff 1).re, (p.coeff 0).re, ?_, ?_⟩
  · have hpos := hv 0 1
    have hneg := hv 0 (-1)
    simp [he, Complex.mul_re, Complex.I_sq] at hpos hneg
    linarith
  · intro x
    simp only [he, ← Complex.ofReal_pow, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring

#print axioms quadratic_of_vertical_growth
end Wigner.NegativeCorrection
