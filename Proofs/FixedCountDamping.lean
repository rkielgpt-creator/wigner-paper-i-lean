module
public import FixedCountKernel

@[expose] public section

/-! # Damping estimates on signed boxes

Complete the square in a column with large Euclidean norm. This handles
arbitrary cancellations between columns, including singular Gram matrices.
-/
noncomputable section
namespace Flandrin.FixedCount.Oscillator
open MeasureTheory
open scoped Matrix

variable {ρ ι : Type*} [Fintype ρ] [Fintype ι]

theorem Z_nonneg (y : ρ → ℝ) : 0 ≤ Z y :=
  Finset.sum_nonneg fun _ _ => Real.log_nonneg (by simp [sq_nonneg])

theorem exp_Z (y : ρ → ℝ) : Real.exp (Z y) = ∏ j, (1 + y j ^ 2) := by
  rw [Z,Real.exp_sum]
  exact Finset.prod_congr rfl fun _ _ => Real.exp_log (by positivity)

theorem Z_lower (y : ρ → ℝ) : 1 + ∑ j, y j ^ 2 ≤ Real.exp (Z y) := by
  rw [exp_Z]
  have h (s : Finset ρ) : 1 + ∑ j ∈ s, y j ^ 2 ≤ ∏ j ∈ s, (1 + y j ^ 2) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      have hp : 0 ≤ ∑ i ∈ s, y i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith only [mul_nonneg (sq_nonneg (y j)) hp,
        mul_le_mul_of_nonneg_left ih (show 0 ≤ 1+y j^2 by positivity)]
  exact h _

theorem scalar_norm (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (E : ρ → ℝ) (θ t : ι → ℝ) :
    ‖scalar P a E θ t‖ = Real.exp (-Z (rows a t)/2) / |∏ i, t i| := by
  rw [scalar,norm_div,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,
    Complex.exp_add,norm_mul,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_exp,
    Complex.ofReal_re,Complex.norm_real,Real.norm_eq_abs]

theorem scalar_norm_le (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (E : ρ → ℝ) (θ t : ι → ℝ)
    (ht : ∀ i, 1 ≤ |t i|) :
    ‖scalar P a E θ t‖ ≤ Real.exp (-Z (rows a t)/2) := by
  rw [scalar_norm,Finset.abs_prod]
  exact div_le_self (Real.exp_pos _).le (Finset.one_le_prod₀ (fun i _ => ht i))

theorem scalar_le_one (P : (ι → ℝ) → ℝ) (a : ρ → ι → ℝ) (E : ρ → ℝ) (θ t : ι → ℝ)
    (ht : ∀ i, 1 ≤ |t i|) :
    ‖scalar P a E θ t‖ ≤ 1 :=
  (scalar_norm_le P a E θ t ht).trans (Real.exp_le_one_iff.mpr (by
    linarith only [Z_nonneg (rows a t)]))

def columnSq (a : ρ → ι → ℝ) (j : ι) : ℝ := ∑ i, a i j ^ 2

def center (a : ρ → ι → ℝ) (j : ι) (t : ι → ℝ) : ℝ :=
  -(∑ i, a i j * (rows a t i - a i j * t j)) / columnSq a j

theorem center_shift (a : ρ → ι → ℝ) (j : ι) (t : ι → ℝ) (x : ℝ) [DecidableEq ι] :
    center a j (Function.update t j x) = center a j t := by
  unfold center
  congr 3
  funext i
  congr 1
  rw [rows,rows,dotProduct,dotProduct,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ j),
    ← Finset.sum_erase_add _ (fun k => a i k * t k) (Finset.mem_univ j),
    add_sub_cancel_right,add_sub_cancel_right]
  exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]

theorem square_lower (a : ρ → ι → ℝ) (j : ι) (t : ι → ℝ) (hp : 0 < columnSq a j) :
    columnSq a j * (t j - center a j t)^2 ≤ ∑ i, rows a t i ^ 2 := by
  let d := t j - center a j t
  have id : ∑ i, a i j * rows a t i = columnSq a j * d := by
    unfold d center
    simp_rw [mul_sub,← mul_assoc,← sq]
    rw [Finset.sum_sub_distrib,← Finset.sum_mul,← columnSq]
    field_simp
    ring
  have hs : 0 ≤ ∑ i, ((rows a t i)^2 - 2 * d * (a i j * rows a t i) + d^2 * (a i j)^2) := by
    exact Finset.sum_nonneg fun i _ => by nlinarith only [sq_nonneg (rows a t i - d * a i j)]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← columnSq, id] at hs
  change columnSq a j * d^2 ≤ _
  linarith only [hs]

theorem off_center (a : ρ → ι → ℝ) (j : ι) (t : ι → ℝ) (h : ℝ)
    (hs : Real.exp (2*h) ≤ columnSq a j)
    (ht : Real.exp (-h/2) ≤ |t j - center a j t|) : h ≤ Z (rows a t) := by
  apply Real.exp_le_exp.mp
  calc
    Real.exp h = Real.exp (2*h) * Real.exp (-h/2)^2 := by
      rw [sq,← Real.exp_add,← Real.exp_add]; congr 1;ring
    _ ≤ columnSq a j * |t j - center a j t| ^ 2 :=
      mul_le_mul hs (pow_le_pow_left₀ (Real.exp_pos _).le ht _) (sq_nonneg _)
        ((Real.exp_pos _).le.trans hs)
    _ ≤ ∑ i, rows a t i ^ 2 := by
      rw [sq_abs]
      exact square_lower a j t ((Real.exp_pos _).trans_le hs)
    _ ≤ _ := by linarith only [Z_lower (rows a t)]

#print axioms off_center
end Flandrin.FixedCount.Oscillator
