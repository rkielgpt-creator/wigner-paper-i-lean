module
public import FixedCountPhaseVariation

@[expose] public section

/-! # Damping and amplitude variation using only column square sums -/
noncomputable section
namespace Flandrin.FixedCount.Oscillation
open MeasureTheory Set WignerPaperIFixedEuler Augmented Oscillator

theorem exp_contraction {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |Real.exp x - Real.exp y| ≤ |x-y| := by
  have h := (convex_Iic (0:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (Real.hasDerivAt_exp t).differentiableAt)
    (C := 1) (fun t ht => by
      rw [(Real.hasDerivAt_exp t).deriv, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr ht)
    (show y ∈ Iic (0:ℝ) from hy) (show x ∈ Iic (0:ℝ) from hx)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem log_contraction {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x-y| := by
  have hd (t : ℝ) (ht : t ∈ Ici (1:ℝ)) := Real.hasDerivAt_log (zero_lt_one.trans_le ht).ne'
  have h := (convex_Ici (1:ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (hd t ht).differentiableAt)
    (C := 1) (fun t ht => by
      rw [(hd t ht).deriv,Real.norm_eq_abs,abs_inv,abs_of_pos (zero_lt_one.trans_le ht)]
      exact inv_le_one_of_one_le₀ ht)
    (show y ∈ Ici (1:ℝ) from hy) (show x ∈ Ici (1:ℝ) from hx)
  simpa only [Real.norm_eq_abs,one_mul] using h

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

omit [Fintype ι] in
theorem pair_columns (b : ρ → ι → ℝ) (j k : ι) {S : ℝ}
    (hb : ∀ i, columnSq b i ≤ S^2) : ∑ i, b i j * b i k ≤ S^2 := by
  have hd : ∑ i, 2 * (b i j * b i k) ≤ ∑ i, ((b i j)^2 + (b i k)^2) :=
    Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg (b i j-b i k)]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← columnSq, ← columnSq] at hd
  linarith only [hb j,hb k,hd]

theorem weighted_rows (b : ρ → ι → ℝ) (j : ι) (y : ι → ℝ) {S R : ℝ}
    (hp : ∀ i k, 0 ≤ b i k) (hb : ∀ k, columnSq b k ≤ S^2)
    (hR : 0 ≤ R) (hy : ∀ k, |y k| ≤ R) :
    ∑ i, b i j * |rowArg b y i| ≤ (Fintype.card ι:ℝ) * (S^2 * R) := by
  calc
    _ ≤ ∑ i, ∑ k, (b i j*b i k) * R := by
      apply Finset.sum_le_sum
      intro i _
      apply (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (hp i j)).trans
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul,abs_of_nonneg (hp i k),← mul_assoc]
      exact mul_le_mul_of_nonneg_left (hy k) (mul_nonneg (hp _ _) (hp _ _))
    _ ≤ ∑ _k : ι, S^2 * R := by
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k _ => by
        rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (pair_columns b j k hb) hR
    _ = _ := by simp

theorem log_term (x y : ℝ) :
    |Real.log (1+x^2)-Real.log (1+y^2)| ≤ (|x|+|y|)*|x-y| := by
  apply (log_contraction (le_add_of_nonneg_right (sq_nonneg _))
    (le_add_of_nonneg_right (sq_nonneg _))).trans
  rw [add_sub_add_left_eq_sub,sq_sub_sq,abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (abs_nonneg _)

theorem damping_variation (b : ρ → ι → ℝ) (j : ι) (y z : ι → ℝ) {d S R : ℝ}
    (hp : ∀ i k, 0 ≤ b i k) (hb : ∀ k, columnSq b k ≤ S^2)
    (hR : 0 ≤ R) (hy : ∀ k, |y k| ≤ R) (hz : ∀ k, |z k| ≤ R)
    (he : ∀ i, rowArg b y i - rowArg b z i = b i j*d) :
    |damping b y-damping b z| ≤ 2 * ((Fintype.card ι:ℝ) * (S^2 * R)) * |d| := by
  rw [damping,damping,← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, (b i j * |rowArg b y i| + b i j * |rowArg b z i|) * |d| := by
      apply Finset.sum_le_sum
      intro i _
      apply (log_term _ _).trans
      rw [he,abs_mul,abs_of_nonneg (hp i j)];ring_nf
      exact le_rfl
    _ ≤ _ := by
      rw [← Finset.sum_mul, Finset.sum_add_distrib,two_mul]
      exact mul_le_mul_of_nonneg_right (add_le_add (weighted_rows b j y hp hb hR hy)
        (weighted_rows b j z hp hb hR hz)) (abs_nonneg _)

#print axioms damping_variation
end Flandrin.FixedCount.Oscillation
