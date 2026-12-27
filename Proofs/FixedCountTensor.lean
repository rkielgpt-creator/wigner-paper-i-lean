module
public import FixedCountNormal
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

/-! # The flat cubic satisfies the tensor hypotheses of Proposition 1.3

For each fixed middle index the matrix of the cubic is a Gram matrix.
Two applications of Cauchy–Schwarz give the geometric-mean inequality
without dividing by any pure cubic coefficient.
-/

noncomputable section
namespace Flandrin.FixedCount

open Matrix
open scoped Matrix

/-- The coefficients supplied by the flat block of Lemma 1.2. -/
structure FlatData (ι : Type*) (n : ℕ) where
  B : ι → Matrix (Fin n) (Fin n) ℝ
  b : ι → Vec n
  v : ι → Vec n
  c : ι → ℝ
  sym : ∀ i, (B i).IsSymm
  psd : ∀ i, (B i).PosSemidef
  compat : ∀ i j, B j *ᵥ v i = B i *ᵥ v j ∧ v i ⬝ᵥ b j = v j ⬝ᵥ b i

namespace FlatData
variable {ι : Type*} {n : ℕ} (D : FlatData ι n)

def T (i j k : ι) : ℝ := D.v i ⬝ᵥ (D.B j *ᵥ D.v k)
def τ (i : ι) : ℝ := D.T i i i

theorem sym_pair (j : ι) (x y : Vec n) :
    x ⬝ᵥ (D.B j *ᵥ y) = y ⬝ᵥ (D.B j *ᵥ x) := by
  simpa only [(D.sym j).eq] using Matrix.dotProduct_transpose_mulVec (D.B j) x y

theorem tensor_swap (i j k : ι) : D.T i j k = D.T i k j := by
  unfold T
  rw [(D.compat k j).1]

theorem tensor_reverse (i j k : ι) : D.T i j k = D.T k j i := D.sym_pair j _ _

theorem tensor_switch (i j k : ι) : D.T i j k = D.T j i k := by
  rw [D.tensor_reverse i j k,D.tensor_swap k j i,D.tensor_reverse k i j]

theorem matrix_nonneg (i : ι) (x : Vec n) : 0 ≤ x ⬝ᵥ (D.B i *ᵥ x) := by
  simpa using (D.psd i).dotProduct_mulVec_nonneg x

theorem τ_nonneg (i : ι) : 0 ≤ D.τ i := D.matrix_nonneg i _

theorem tensor_cauchy (i j k : ι) : D.T i j k ^ 2 ≤ D.T i i j * D.T k k j := by
  have h (s : ℝ) : 0 ≤ D.T i j i * (s*s) + (2*D.T i j k)*s + D.T k j k := by
    have h0 := D.matrix_nonneg j (s • D.v i + D.v k)
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, smul_dotProduct,
      dotProduct_add, dotProduct_smul, smul_eq_mul, D.sym_pair j (D.v k) (D.v i)] at h0
    unfold T
    linarith only [h0]
  have hd := discrim_le_zero h
  rw [D.tensor_swap i i j, D.tensor_swap k k j]
  unfold discrim at hd
  linarith only [hd]

/-- The repeated-index bound includes vanishing pure coefficients. -/
theorem tensor_repeated (i j : ι) : D.T i i j ^ 3 ≤ D.τ i ^ 2 * D.τ j := by
  have hx : 0 ≤ D.T i i j := by rw [D.tensor_swap]; exact D.matrix_nonneg j _
  have hy : 0 ≤ D.T j j i := by rw [D.tensor_swap]; exact D.matrix_nonneg i _
  have h₁ : D.T i i j ^ 2 ≤ D.τ i * D.T j j i := D.tensor_cauchy i i j
  have h₂ : D.T j j i ^ 2 ≤ D.τ j * D.T i i j := D.tensor_cauchy j j i
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    exact (by simp : (0:ℝ)^3 ≤ 0).trans (mul_nonneg (sq_nonneg _) (D.τ_nonneg _))
  apply le_of_mul_le_mul_right _ h
  calc
    _ = (D.T i i j ^ 2)^2 := by ring
    _ ≤ (D.τ i * D.T j j i)^2 := pow_le_pow_left₀ (sq_nonneg _) h₁ _
    _ = D.τ i ^ 2 * D.T j j i ^ 2 := mul_pow _ _ _
    _ ≤ D.τ i ^ 2 * (D.τ j * D.T i i j) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

theorem tensor_bound (i j k : ι) :
    |D.T i j k| ≤ (D.τ i * D.τ j * D.τ k) ^ (1/3:ℝ) := by
  have hx : 0 ≤ D.T i i j := by rw [D.tensor_swap]; exact D.matrix_nonneg j _
  have hy : 0 ≤ D.T k k j := by rw [D.tensor_swap]; exact D.matrix_nonneg j _
  have hi := D.τ_nonneg i
  have hj := D.τ_nonneg j
  have hk := D.τ_nonneg k
  rw [one_div, Real.le_rpow_inv_iff_of_pos (abs_nonneg _) (by positivity) (by norm_num)]
  norm_num
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 2 ≠ (0:ℕ))).mp
  calc
    _ = (D.T i j k ^ 2)^3 := by rw [← pow_mul, Nat.mul_comm, pow_mul, sq_abs]
    _ ≤ (D.T i i j * D.T k k j)^3 :=
      pow_le_pow_left₀ (sq_nonneg _) (D.tensor_cauchy i j k) _
    _ = D.T i i j ^ 3 * D.T k k j ^ 3 := mul_pow _ _ _
    _ ≤ (D.τ i ^ 2 * D.τ j) * (D.τ k ^ 2 * D.τ j) :=
      mul_le_mul (D.tensor_repeated i j) (D.tensor_repeated k j) (by positivity) (by positivity)
    _ = _ := by ring

variable [Fintype ι]

def shift (t : ι → ℝ) : Vec n := ∑ i, t i • D.v i

def matrix (t : ι → ℝ) : Matrix (Fin n) (Fin n) ℝ := ∑ i, t i • D.B i

def cubic (t : ι → ℝ) : ℝ := (D.shift t ⬝ᵥ (D.matrix t *ᵥ D.shift t)) / 12

theorem cubic_tensor (t : ι → ℝ) :
    D.cubic t = (∑ i, ∑ j, ∑ k, D.T i j k * t i * t j * t k) / 12 := by
  unfold cubic shift matrix
  rw [sum_dotProduct]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.sum_mulVec, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.mulVec_sum, dotProduct_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, dotProduct_smul]
  simp only [smul_eq_mul,T]
  ring

#print axioms tensor_bound
#print axioms cubic_tensor
end FlatData
end Flandrin.FixedCount
