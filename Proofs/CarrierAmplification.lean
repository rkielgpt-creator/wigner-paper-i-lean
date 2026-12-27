module
public import IndexLimit
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

@[expose] public section

/-!
# Strict negative subspace from a large cross block

Paper I, Lemma 3.6. In the linear-first Gram convention we use the rows
`(-d C⁻¹, I)` instead of the polar factor. Their cross terms give exactly
`-2d I` and each transformed diagonal block is bounded entrywise.
-/

noncomputable section
open scoped ComplexConjugate
open Flandrin Matrix
namespace Wigner.NegativeCorrection

variable {ι : Type*} [Fintype ι] {M : ℝ}

private theorem block_gram_upper {A : ι → ι → ℂ}
    (hM : 0 ≤ M) (hA : ∀ i j, ‖A i j‖ ≤ M) (u : ι → ℂ) :
    gramEval A u ≤ Fintype.card ι * M * ∑ i, ‖u i‖ ^ 2 := by
  have h (i j : ι) : (u i * conj (u j) * A i j).re ≤
      ‖u i‖ ^ 2 * (M / 2) + ‖u j‖ ^ 2 * (M / 2) := by
    calc
      _ ≤ ‖u i * conj (u j) * A i j‖ := Complex.re_le_norm _
      _ = ‖u i‖ * ‖u j‖ * ‖A i j‖ := by rw [norm_mul, norm_mul, Complex.norm_conj]
      _ ≤ ‖u i‖ * ‖u j‖ * M := mul_le_mul_of_nonneg_left (hA i j) (by positivity)
      _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg (‖u i‖ - ‖u j‖)) hM]
  unfold gramEval
  simp_rw [Complex.re_sum]
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j).trans ?_
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, ← Finset.sum_mul]
  exact le_of_eq (by ring)

private theorem block_gramCongr_bound {A H : ι → ι → ℂ}
    (hn : 0 < (Fintype.card ι : ℝ))
    (hA : ∀ i j, ‖A i j‖ ≤ M) (hH : ∀ i j, ‖H i j‖ ≤ (Fintype.card ι : ℝ)⁻¹)
    (a b : ι) : ‖gramCongr A H a b‖ ≤ M := by
  let n : ℝ := Fintype.card ι
  have hh (i j : ι) : ‖H a i * conj (H b j) * A i j‖ ≤ n⁻¹ * n⁻¹ * M := by
    rw [norm_mul, norm_mul, Complex.norm_conj]
    exact mul_le_mul (mul_le_mul (hH a i) (hH b j) (norm_nonneg _) (by positivity))
      (hA i j) (norm_nonneg _) (by positivity)
  unfold gramCongr
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hh i j)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, n]
  exact le_of_eq (by field_simp)

variable [DecidableEq ι]

private theorem block_strict_neg {A : ι → ι → ℂ} {r : ℝ}
    (hM : 0 ≤ M) (hA : ∀ i j, ‖A i j‖ ≤ M)
    (hr : Fintype.card ι * M < r) :
    StrictNegGram (fun i j => A i j - if i = j then (r : ℂ) else 0) := by
  intro u hu
  have hu' : 0 < ∑ i, ‖u i‖ ^ 2 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
    exact Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨a, Finset.mem_univ _,
      pow_pos (norm_pos_iff.mpr ha) _⟩
  have hv := (block_gram_upper hM hA u).trans_lt (mul_lt_mul_of_pos_right hr hu')
  refine sub_neg.mpr hv |>.trans_le' (le_of_eq ?_)
  simp [gramEval, mul_sub, Finset.sum_sub_distrib, mul_ite, Complex.mul_conj,
    Complex.re_sum, Complex.sq_norm, Finset.sum_mul, mul_comm r]

private def blockRows (H : ι → ι → ℂ) (i : ι) : ι ⊕ ι → ℂ :=
  Sum.elim (H i) (fun j => if i = j then 1 else 0)

private theorem block_identity {K : ι ⊕ ι → ι ⊕ ι → ℂ}
    {C : Matrix ι ι ℂ} {H : ι → ι → ℂ} {d : ℝ}
    (hcross : ∀ i j, K (.inl i) (.inr j) = C i j)
    (hswap : ∀ i j, K (.inr j) (.inl i) = conj (C i j))
    (hh : ∀ i j, (∑ a, H i a * C a j) = if i = j then -(d : ℂ) else 0) (i j : ι) :
    gramCongr K (blockRows H) i j =
      gramCongr (fun a b => K (.inl a) (.inl b)) H i j + K (.inr i) (.inr j) -
        if i = j then ((2 * d : ℝ) : ℂ) else 0 := by
  have hh' : (∑ a, conj (H j a) * conj (C a i)) =
      if i = j then -(d : ℂ) else 0 := by
    simpa only [map_sum, map_mul, map_neg, apply_ite, Complex.conj_ofReal, map_zero,
      eq_comm (a := j) (b := i)] using congrArg conj (hh j i)
  simp [gramCongr, blockRows, Fintype.sum_sum_type, Finset.sum_add_distrib, hcross, hswap,
    apply_ite, ite_mul, hh, hh']
  split <;> ring

/-- A cross-block inverse small enough to beat the fixed dimensional loss
produces k + 1 independent strictly negative directions. -/
theorem not_atMostNegSquares_of_inverse {k : ℕ}
    {K : Fin (k+1) ⊕ Fin (k+1) → Fin (k+1) ⊕ Fin (k+1) → ℂ}
    {C : Matrix (Fin (k+1)) (Fin (k+1)) ℂ} {T : ℝ}
    (hcross : ∀ i j, K (.inl i) (.inr j) = C i j)
    (hswap : ∀ i j, K (.inr j) (.inl i) = conj (C i j))
    (hdet : C.det ≠ 0)
    (hL : ∀ i j, ‖K (.inl i) (.inl j)‖ ≤ M)
    (hR : ∀ i j, ‖K (.inr i) (.inr j)‖ ≤ M)
    (hT : 0 < T) (hdom : ((k+1 : ℕ) : ℝ) ^ 2 * M < T)
    (hinv : ∀ i j, ‖C⁻¹ i j‖ ≤ T⁻¹) : ¬ AtMostNegSquares k K := by
  let n : ℝ := Fintype.card (Fin (k+1))
  have hn : 0 < n := by simp only [n, Fintype.card_fin]; positivity
  have hM : 0 ≤ M := (norm_nonneg _).trans (hL 0 0)
  let d := T / n
  have hd : 0 < d := div_pos hT hn
  let H (i j : Fin (k+1)) := -(d : ℂ) * C⁻¹ i j
  have hH (i j) : ‖H i j‖ ≤ n⁻¹ := by
    unfold H
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hd]
    refine (mul_le_mul_of_nonneg_left (hinv i j) hd.le).trans_eq ?_
    unfold d
    field_simp
  have hh (i j) : (∑ a, H i a * C a j) = if i = j then -(d : ℂ) else 0 := by
    simp only [H, mul_assoc, ← Finset.mul_sum, ← Matrix.mul_apply,
      C.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hdet), Matrix.one_apply, mul_ite,
      mul_one, mul_zero]
  let L (i j : Fin (k+1)) := K (.inl i) (.inl j)
  let G (i j : Fin (k+1)) := gramCongr L H i j + K (.inr i) (.inr j)
  have hG (i j) : ‖G i j‖ ≤ 2 * M :=
    (norm_add_le _ _).trans ((add_le_add
      (block_gramCongr_bound (A := L) hn hL hH i j) (hR i j)).trans_eq (two_mul M).symm)
  have hsmall : n * (2 * M) < 2 * d := by
    have h' : n ^ 2 * M < T := by simpa only [n, Fintype.card_fin] using hdom
    unfold d
    rw [← mul_div_assoc, lt_div_iff₀ hn]
    linarith only [h']
  intro hk
  apply hk (blockRows H)
  have eq : gramCongr K (blockRows H) =
      (fun i j => G i j - if i = j then ((2 * d : ℝ) : ℂ) else 0) :=
    funext fun i => funext fun j => block_identity hcross hswap hh i j
  rw [eq]
  exact block_strict_neg (by positivity) hG hsmall

#print axioms not_atMostNegSquares_of_inverse
end Wigner.NegativeCorrection
