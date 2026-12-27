module
public import Mathlib.Analysis.Matrix.Spectrum
public import IndexLimit

@[expose] public section

/-!
# From negative compressions to the spectral count

OUR-ADAPTATION by Ryan Kielhorn's Wigner Lean team of Paper I,
unbounded.tex 259-306. A list of indices of negative eigenvalues gives
orthonormal eigenvectors even when the eigenvalues coincide. Their
conjugates are the rows in the linear-first convention for gramCongr.
-/
noncomputable section
open scoped ComplexConjugate
open Matrix
namespace Flandrin
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} {k : ℕ}

omit [DecidableEq ι] in
private theorem row_eq (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    (∑ i, ∑ j, conj (x i) * conj (conj (y j)) * M i j) =
      (M *ᵥ y) ⬝ᵥ star x := by
  simp only [mulVec, dotProduct, Pi.star_apply, Complex.star_def,
    starRingEnd_self_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (conj (x i)), mul_comm _ (M i j), ← mul_assoc]

private theorem eigen_row (hA : A.IsHermitian) (a b : ι) :
    (∑ i, ∑ j, conj (hA.eigenvectorBasis a i) *
      conj (conj (hA.eigenvectorBasis b j)) * A i j) =
      if a = b then (hA.eigenvalues b : ℂ) else 0 := by
  calc
    _ = (A *ᵥ (hA.eigenvectorBasis b).ofLp) ⬝ᵥ star (hA.eigenvectorBasis a).ofLp :=
      row_eq A _ _
    _ = _ := by
      rw [hA.mulVec_eigenvectorBasis, smul_dotProduct,
        ← EuclideanSpace.inner_eq_star_dotProduct, OrthonormalBasis.inner_eq_ite,
        Complex.real_smul, mul_ite, mul_one, mul_zero]

/-- Count strictly negative eigenvalues with multiplicity. The indices
parametrize all roots by IsHermitian.roots_charpoly_eq_eigenvalues. -/
theorem AtMostNegSquares.count (h : AtMostNegSquares k A) (hA : A.IsHermitian) :
    Fintype.card {i : ι // hA.eigenvalues i < 0} ≤ k := by
  by_contra! hh
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (k+1)) ≤ Fintype.card {i : ι // hA.eigenvalues i < 0} by
      rw [Fintype.card_fin]; exact hh)
  let C (a : Fin (k+1)) (i : ι) := conj (hA.eigenvectorBasis (f a).val i)
  have hd (a b : Fin (k+1)) : gramCongr A C a b =
      if a = b then (hA.eigenvalues (f b).val : ℂ) else 0 := by
    simp only [gramCongr, C, eigen_row hA, Subtype.val_inj, f.injective.eq_iff]
  apply h C
  intro u hu
  have he : gramEval (gramCongr A C) u =
      ∑ a, Complex.normSq (u a) * hA.eigenvalues (f a).val := by
    simp [gramEval, hd, mul_ite, Complex.mul_conj, Complex.re_sum]
  rw [he]
  refine Finset.sum_neg' (fun a _ => mul_nonpos_of_nonneg_of_nonpos
    (Complex.normSq_nonneg _) (f a).property.le) ?_
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hu
  exact ⟨a,Finset.mem_univ _,mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr ha) (f a).property⟩

#print axioms AtMostNegSquares.count
end Flandrin
