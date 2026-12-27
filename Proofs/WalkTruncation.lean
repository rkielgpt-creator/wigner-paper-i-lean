module
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Truncating the planar walk statistic

The scalar moment argument in Theorem 7.1 of the bounded planar draft,
`research/manuscript/planar/walk.tex` at ad762bdcbb1f5a5fc67bc9b81f14acb0f9e21289.
The walk criterion is due to the Astra 6.3 bounded-planar researcher.
This proof uses only the even moment budget, bypassing fractional Gamma estimates.

The intended probability law is the coherent-state spectral measure averaged
over the center and over scales with density exp(-t). The operator norm
bound √(t/2) gives the budget by integration. Constructing that measure and
identifying its moments with the geometric walk integrals are separate steps.
-/

open MeasureTheory Filter Finset
open scoped Topology
noncomputable section

namespace Wigner.Walk

/-- Only even moments and their integrability are required for the truncation. -/
structure MomentBound (μ : Measure ℝ) : Prop where
  integrable : ∀ j : ℕ, Integrable (fun x : ℝ => x ^ (2 * j)) μ
  bound : ∀ j : ℕ, (∫ x, x ^ (2 * j) ∂μ) ≤ (j.factorial : ℝ) / 2 ^ j

/-- Factorial normalization as in the walk integral identity. -/
def coefficient (μ : Measure ℝ) (k : ℕ) : ℝ :=
  (∫ x, x ^ k ∂μ) / k.factorial

/-- Finite statistic with the manuscript's odd cutoff. -/
def statistic (μ : Measure ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ range (2 * n ^ 2 + 2), (n : ℝ) ^ k * coefficient μ k

private def majorant (n j : ℕ) : ℝ :=
  (n : ℝ) ^ (2 * j) * j.factorial / (2 ^ j * (2 * j).factorial)

private lemma majorant_nonneg (n j : ℕ) : 0 ≤ majorant n j := by
  unfold majorant
  positivity

private lemma first_majorant {n j : ℕ} (hj : n ^ 2 ≤ j) :
    majorant n j ≤ 1 / 2 ^ j := by
  have hfac : (j.factorial : ℝ) * (j + 1 : ℝ) ^ j ≤ ((2 * j).factorial : ℝ) := by
    rw [two_mul]
    exact_mod_cast Nat.factorial_mul_pow_le_factorial (m := j) (n := j)
  have hpow : (n : ℝ) ^ (2 * j) ≤ (j + 1 : ℝ) ^ j := by
    rw [pow_mul]
    have h : (n : ℝ) ^ 2 ≤ (j : ℝ) := by exact_mod_cast hj
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  unfold majorant
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have : (n : ℝ) ^ (2 * j) * j.factorial ≤ ((2 * j).factorial : ℝ) := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans hfac
  rw [one_mul, mul_comm (2 ^ j : ℝ)]
  exact mul_le_mul_of_nonneg_right this (by positivity)

private lemma majorant_step {n j : ℕ} (hj : n ^ 2 ≤ j) :
    8 * majorant n (j + 1) ≤ majorant n j := by
  have iden : 4 * (2 * (j : ℝ) + 1) * majorant n (j + 1) =
      (n : ℝ) ^ 2 * majorant n j := by
    unfold majorant
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
      Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j), Nat.factorial_succ j]
    push_cast
    simp only [pow_succ]
    field_simp
    ring
  have hj' : (n : ℝ) ^ 2 ≤ (j : ℝ) := by exact_mod_cast hj
  apply le_of_mul_le_mul_left _ (show 0 < 4 * (2 * (j : ℝ) + 1) by positivity)
  calc
    _ = 8 * (4 * (2 * (j : ℝ) + 1) * majorant n (j + 1)) := by ring
    _ = 8 * (n : ℝ) ^ 2 * majorant n j := by rw [iden, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (majorant_nonneg _ _)

private lemma majorant_decay {n j : ℕ} (hj : n ^ 2 ≤ j) (k : ℕ) :
    majorant n (k + j) ≤ 1 / 2 ^ j / 2 ^ (2 * k) := by
  induction k with
  | zero => simpa using first_majorant hj
  | succ k ih =>
    rw [show k + 1 + j = k + j + 1 by omega, mul_add, mul_one, pow_add]
    have h := majorant_step (n := n) (j := k + j) (by omega)
    have h0 := majorant_nonneg n (k + j)
    rw [← div_div]
    linarith

private def term (n k : ℕ) (x : ℝ) : ℝ := ((n : ℝ) * x) ^ k / k.factorial

private lemma norm_term (n k : ℕ) (x : ℝ) :
    ‖term n k x‖ = |(n : ℝ) * x| ^ k / k.factorial := by
  simp [term, Real.norm_eq_abs]

/-- A pointwise weighted Young inequality, valid on both spectral half-lines. -/
private lemma odd_le_neighbors (n j : ℕ) (x : ℝ) :
    ‖term n (2 * j + 1) x‖ ≤
      ‖term n (2 * j) x‖ / 4 + 2 * ‖term n (2 * (j + 1)) x‖ := by
  rw [norm_term, norm_term, norm_term, show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
    Nat.factorial_succ (2 * j + 1), Nat.factorial_succ (2 * j)]
  push_cast
  let y := |(n : ℝ) * x|
  have h : 4 * y * (2 * (j : ℝ) + 1 + 1) ≤
      (2 * (j : ℝ) + 1) * (2 * j + 1 + 1) + 8 * y ^ 2 := by
    nlinarith [sq_nonneg (4 * y - (2 * (j : ℝ) + 2))]
  have h' := mul_le_mul_of_nonneg_left h (pow_nonneg (abs_nonneg ((n : ℝ) * x)) (2 * j))
  change y ^ _ / _ ≤ y ^ _ / _ / _ + _ * (y ^ _ / _)
  change y ^ (2 * j) * _ ≤ y ^ (2 * j) * _ at h'
  simp only [pow_succ]
  field_simp
  linarith

variable {μ : Measure ℝ}

/-- All integer powers, including the odd ones, are integrable. -/
lemma MomentBound.integrable_pow [IsProbabilityMeasure μ] (h : MomentBound μ) (k : ℕ) :
    Integrable (fun x : ℝ => x ^ k) μ := by
  refine ((integrable_const (μ := μ) (1 : ℝ)).add (h.integrable k)).mono'
    ((continuous_id.pow k).aestronglyMeasurable) ?_
  filter_upwards with x
  simp only [Pi.add_apply, Real.norm_eq_abs, two_mul, pow_add]
  nlinarith [sq_nonneg (|x ^ k| - 1), sq_abs (x ^ k), abs_nonneg (x ^ k)]

private lemma term_integrable [IsProbabilityMeasure μ] (h : MomentBound μ) (n k : ℕ) :
    Integrable (term n k) μ := by
  unfold term
  simpa only [mul_pow] using
    ((h.integrable_pow k).const_mul ((n : ℝ) ^ k)).div_const (k.factorial : ℝ)

private lemma even_integral (h : MomentBound μ) (n j : ℕ) :
    (∫ x, ‖term n (2 * j) x‖ ∂μ) ≤ majorant n j := by
  have ht (x : ℝ) : ‖term n (2 * j) x‖ =
      (n : ℝ) ^ (2 * j) * x ^ (2 * j) / (2 * j).factorial := by
    rw [norm_term, ← abs_pow, abs_of_nonneg (Even.pow_nonneg (even_two_mul j) _), mul_pow]
  simp only [ht, integral_div, integral_const_mul]
  unfold majorant
  rw [← div_div, mul_div_assoc _ _ (2 ^ j : ℝ)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (h.bound j) (by positivity)) (by positivity)

private lemma odd_integral [IsProbabilityMeasure μ] (h : MomentBound μ) {n j : ℕ}
    (hj : n ^ 2 ≤ j) :
    (∫ x, ‖term n (2 * j + 1) x‖ ∂μ) ≤ majorant n j / 2 := by
  have he := (term_integrable h n (2 * j)).norm.div_const (4 : ℝ)
  have hf := (term_integrable h n (2 * (j + 1))).norm.const_mul (2 : ℝ)
  have hx := integral_mono (term_integrable h n (2 * j + 1)).norm
    (he.add hf) (odd_le_neighbors n j)
  simp only [Pi.add_apply, integral_add he hf, integral_div, integral_const_mul] at hx
  linarith [even_integral h n j, even_integral h n (j + 1), majorant_step hj]

variable [IsProbabilityMeasure μ]

/-- Starting with the first omitted term, the integrated absolute terms
are bounded individually by a summable sequence of total mass 2^(-n²). -/
theorem MomentBound.tail_term (h : MomentBound μ) (n i : ℕ) :
    (∫ x, ‖((n : ℝ) * x) ^ (i + (2 * n ^ 2 + 2)) /
        (↑(i + (2 * n ^ 2 + 2)).factorial : ℝ)‖ ∂μ) ≤
      1 / 2 ^ (n ^ 2) / 2 / 2 ^ i := by
  change (∫ x, ‖term n (i + (2 * n ^ 2 + 2)) x‖ ∂μ) ≤ _
  rw [div_div (1 : ℝ) _ 2, ← pow_succ]
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show i = 2 * k by omega, show 2 * k + (2 * n ^ 2 + 2) =
        2 * (k + (n ^ 2 + 1)) by omega]
    exact (even_integral h _ _).trans (majorant_decay (by omega) k)
  · rw [show i = 2 * k + 1 by omega, show 2 * k + 1 + (2 * n ^ 2 + 2) =
        2 * (k + (n ^ 2 + 1)) + 1 by omega, pow_succ (2 : ℝ) (2 * k), ← div_div]
    exact (odd_integral h (by omega)).trans
      (div_le_div_of_nonneg_right (majorant_decay (by omega) k) (by norm_num))

private lemma term_summable (h : MomentBound μ) (n : ℕ) :
    Summable (fun i => ∫ x, ‖term n i x‖ ∂μ) := by
  apply (summable_nat_add_iff (2 * n ^ 2 + 2)).mp
  exact (hasSum_geometric_two' (1 / 2 ^ (n ^ 2))).summable.of_nonneg_of_le
    (fun _ => integral_nonneg fun _ => norm_nonneg _) (h.tail_term n)

/-- The exponential is integrable even with the absolute value in the exponent. -/
lemma MomentBound.integrable_exp_abs (h : MomentBound μ) (n : ℕ) :
    Integrable (fun x : ℝ => Real.exp |(n : ℝ) * x|) μ := by
  have hs := term_summable h n
  have ha : Summable (fun i => ∫ x, ‖‖term n i x‖‖ ∂μ) := by
    simpa only [norm_norm] using hs
  have hi := integral_tsum_of_summable_integral_norm
    (fun i => (term_integrable h n i).norm) ha
  have hpos := hs.le_tsum 0 (fun _ _ => integral_nonneg fun _ => norm_nonneg _)
  rw [hi] at hpos
  have ht (x : ℝ) : (∑' i, ‖term n i x‖) = Real.exp |(n : ℝ) * x| := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact tsum_congr (fun i => norm_term n i x)
  simp only [ht] at hpos
  by_contra hfail
  rw [integral_undef hfail] at hpos
  norm_num [term] at hpos

/-- Exponential integrability with the signed spectral variable. -/
lemma MomentBound.integrable_exp (h : MomentBound μ) (n : ℕ) :
    Integrable (fun x : ℝ => Real.exp ((n : ℝ) * x)) μ := by
  refine (h.integrable_exp_abs n).mono' (by fun_prop) ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
  exact le_abs_self _

/-- The full series has the actual exponential integral as its sum. -/
theorem MomentBound.hasSum (h : MomentBound μ) (n : ℕ) :
    HasSum (fun k => (n : ℝ) ^ k * coefficient μ k)
      (∫ x, Real.exp ((n : ℝ) * x) ∂μ) := by
  have hs := hasSum_integral_of_summable_integral_norm (term_integrable h n)
    (term_summable h n)
  have ht (k : ℕ) : (∫ x, term n k x ∂μ) = (n : ℝ) ^ k * coefficient μ k := by
    simp only [term, coefficient, mul_pow, integral_div, integral_const_mul, mul_div_assoc]
  have he (x : ℝ) : (∑' k, term n k x) = Real.exp ((n : ℝ) * x) := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    rfl
  simpa only [ht, he] using hs

/-- Error at degree 2n² + 1, uniform over all laws with the even moment budget. -/
theorem MomentBound.truncation (h : MomentBound μ) (n : ℕ) :
    |(∫ x, Real.exp ((n : ℝ) * x) ∂μ) - statistic μ n| ≤ 1 / 2 ^ (n ^ 2) := by
  let a (k : ℕ) := (n : ℝ) ^ k * coefficient μ k
  let m := 2 * n ^ 2 + 2
  have hs := h.hasSum n
  have htail : (∫ x, Real.exp ((n : ℝ) * x) ∂μ) - statistic μ n =
      ∑' i, a (i + m) := by
    rw [← hs.tsum_eq, ← hs.summable.sum_add_tsum_nat_add m]
    exact add_sub_cancel_left (statistic μ n) (∑' i, a (i + m))
  have hbound (i : ℕ) : ‖a (i + m)‖ ≤ 1 / 2 ^ (n ^ 2) / 2 / 2 ^ i := by
    have ht : a (i + m) = ∫ x, term n (i + m) x ∂μ := by
      simp only [a, term, coefficient, mul_pow, integral_div, integral_const_mul, mul_div_assoc]
    rw [ht]
    exact (norm_integral_le_integral_norm _).trans (h.tail_term n i)
  have hg := hasSum_geometric_two' (1 / 2 ^ (n ^ 2))
  have ha := hg.summable.of_nonneg_of_le (fun i => norm_nonneg (a (i + m))) hbound
  rw [htail, ← Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm ha).trans
    ((ha.tsum_le_tsum hbound hg.summable).trans hg.tsum_eq.le)

/-- A nonnegative first moment controls the averaged exponential from below. -/
lemma MomentBound.one_le_integral_exp (h : MomentBound μ) (n : ℕ)
    (hm : 0 ≤ ∫ x, x ∂μ) :
    1 ≤ ∫ x, Real.exp ((n : ℝ) * x) ∂μ := by
  have hx : Integrable (fun x : ℝ => (n : ℝ) * x) μ := by
    simpa using (h.integrable_pow 1).const_mul (n : ℝ)
  have hg := integrable_const (μ := μ) (1 : ℝ)
  have hle := integral_mono (hx.add hg) (h.integrable_exp n)
    (fun x => Real.add_one_le_exp ((n : ℝ) * x))
  simp only [Pi.add_apply, integral_add hx hg] at hle
  rw [integral_const_mul (μ := μ) (n : ℝ) (fun x : ℝ => x)] at hle
  simpa using (add_le_add_left (mul_nonneg (Nat.cast_nonneg n) hm)
    (∫ _ : ℝ, (1 : ℝ) ∂μ)).trans hle

/-- Positivity of every finite test in Theorem 7.1, including n = 1. -/
theorem MomentBound.statistic_pos (h : MomentBound μ) {n : ℕ} (hn : 0 < n)
    (hm : 0 ≤ ∫ x, x ∂μ) : 0 < statistic μ n := by
  have hsmall : 1 / (2 : ℝ) ^ (n ^ 2) < 1 := by
    rw [div_lt_one (by positivity)]
    exact one_lt_pow₀ (by norm_num) (by positivity)
  linarith [h.one_le_integral_exp n hm, (abs_le.mp (h.truncation n)).2]

#print axioms MomentBound.tail_term
#print axioms MomentBound.integrable_exp
#print axioms MomentBound.hasSum
#print axioms MomentBound.truncation
#print axioms MomentBound.statistic_pos

end Wigner.Walk
