module
public import NegativeCount

@[expose] public section

/-!
# Negative index and the Hermitian eigenvalue count

The converse to `AtMostNegSquares.count` used in Paper I, Lemma 3.6.
The projection of a strictly negative subspace onto the coordinates
of the negative eigenvalues is injective.
-/

noncomputable section
open scoped ComplexConjugate
open Flandrin Matrix
namespace Wigner.NegativeCorrection

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

private theorem diagonal_index {d : ι → ℝ}
    (h : Fintype.card {i : ι // d i < 0} ≤ k) :
    AtMostNegSquares k (diagonal (fun i => (d i : ℂ))) := by
  intro C hn
  let W : Matrix (Fin (k+1)) {i : ι // d i < 0} ℂ := Matrix.of fun i j => C i j.val
  have hW : Function.Injective W.vecMulLinear := by
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    by_contra hne
    let v (i : ι) := ∑ a, u a * C a i
    have hv (i : ι) (hi : d i < 0) : v i = 0 :=
      congrFun hu ⟨i,hi⟩
    let D : Matrix ι ι ℂ := diagonal fun i => (d i : ℂ)
    have he : gramEval (gramCongr D C) u = gramEval D v :=
      congrArg Complex.re (congrFun (congrFun (gramCongr_comp D C (fun _ : Unit => u)) ()) ())
    have he' : gramEval D v = ∑ i, Complex.normSq (v i) * d i := by
      simp [gramEval, D, diagonal_apply, mul_ite, Complex.mul_conj, Complex.re_sum]
    have hh := hn u hne
    change gramEval (gramCongr D C) u < 0 at hh
    rw [he, he'] at hh
    refine hh.not_ge (Finset.sum_nonneg fun i _ => ?_)
    rcases lt_or_ge (d i) 0 with hi | hi
    · simp [hv i hi]
    · exact mul_nonneg (Complex.normSq_nonneg _) hi
  have hf : k + 1 ≤ Fintype.card {i : ι // d i < 0} := by
    simpa only [Module.finrank_pi, Fintype.card_fin] using
      LinearMap.finrank_le_finrank_of_injective hW
  exact Nat.not_succ_le_self k (hf.trans h)

omit [DecidableEq ι] in
private theorem matrix_congr (D U : Matrix ι ι ℂ) :
    gramCongr D U = (fun i j => (U * D * star U) i j) := by
  funext i j
  simp only [gramCongr, Matrix.mul_apply, Matrix.star_apply, Complex.star_def,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ac_rfl

/-- A strict compression on k + 1 rows forces more than k strict negative
eigenvalues, counted with multiplicity. -/
theorem lt_count_of_not_atMostNegSquares {A : Matrix ι ι ℂ}
    (h : ¬ AtMostNegSquares k A) (hA : A.IsHermitian) :
    k < Fintype.card {i : ι // hA.eigenvalues i < 0} := by
  by_contra! hk
  let U : Matrix ι ι ℂ := hA.eigenvectorUnitary.val
  have hh := (diagonal_index hk).congr U
  rw [matrix_congr] at hh
  apply h
  rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply]
  exact hh

#print axioms lt_count_of_not_atMostNegSquares
end Wigner.NegativeCorrection
