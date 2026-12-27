module
public import Sparse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace Flandrin
open Polynomial Finset Matrix Set
open scoped Polynomial BigOperators Matrix
noncomputable section

/-- Monomial evaluation alternant (rows exponents, columns nodes). -/
def alt {n : ℕ} (m : Fin n → ℕ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => x j ^ m i

theorem alt_ne_zero {n : ℕ} (m : Fin n → ℕ) (hm : Function.Injective m)
    (x : Fin n → ℝ) (hx : Function.Injective x) (hpos : ∀ i, 0 < x i) :
    (alt m x).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v,hv,hker⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet
  let P : ℝ[X] := ∑ i, Polynomial.monomial (m i) (v i)
  have coefP (i : Fin n) : P.coeff (m i) = v i := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, hm.eq_iff]
    simp
  have hP : P ≠ 0 := by
    intro he
    apply hv
    ext i
    simpa [he] using (coefP i).symm
  have hsubset : P.support ⊆ Finset.univ.image m := by
    intro k hk
    by_contra h
    have hne (i : Fin n) : k ≠ m i := by
      intro hi
      exact h (Finset.mem_image.mpr ⟨i,Finset.mem_univ i,hi.symm⟩)
    have he : P.coeff k = 0 := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial_apply, hne, if_false, Finset.sum_const_zero]
    exact (Polynomial.mem_support_iff.mp hk) he
  have heval (j : Fin n) : P.IsRoot (x j) := by
    have h := congrFun hker j
    simpa [P,Polynomial.IsRoot,Polynomial.eval_finsetSum,Polynomial.eval_monomial,
      Matrix.vecMul, dotProduct, alt,mul_comm] using h
  let R := P.roots.filter (0 < ·)
  have hroots : Finset.univ.image x ⊆ R.toFinset := by
    intro z hz
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
    exact Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr
      ⟨(Polynomial.mem_roots hP).mpr (heval j), hpos j⟩)
  have h1 := (Finset.card_le_card hroots).trans R.toFinset_card_le
  have h2 := Finset.card_le_card hsubset
  rw [Finset.card_image_of_injective _ hx, Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.card_image_of_injective _ hm, Finset.card_univ, Fintype.card_fin] at h2
  have h3 := sparse_positive_roots P hP
  rw [Multiset.countP_eq_card_filter] at h3
  exact Nat.not_lt_of_ge (h2.trans h1) h3

/-- Across the positive ordered chamber, fixed distinct monomial rows give determinants
of a single strict sign. The row exponents may be in any order. -/
theorem alt_same_sign {n : ℕ} (m : Fin n → ℕ) (hm : Function.Injective m)
    (x y : Fin n → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (px : ∀ i, 0 < x i) (py : ∀ i, 0 < y i) :
    0 < (alt m x).det * (alt m y).det := by
  classical
  let z (t : ℝ) (i : Fin n) := (1-t)*x i+t*y i
  let D (t : ℝ) := (alt m (z t)).det
  have hd : Continuous D := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => by dsimp [alt,z]; fun_prop
  have h0 : D 0 = (alt m x).det := by simp [D,z]
  have h1 : D 1 = (alt m y).det := by simp [D,z]
  have hn (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : D t ≠ 0 := by
    apply alt_ne_zero _ hm _ 
    · apply StrictMono.injective
      intro i j hij
      dsimp [z]
      have h := hx hij
      have g := hy hij
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · simp [←ht0,h]
      · nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr h.le),
          mul_pos ht0 (sub_pos.mpr g)]
    · intro i
      dsimp [z]
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · simpa [←ht0] using px i
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) (px i).le)
          (mul_pos ht0 (py i))
  rw [← h0, ← h1]
  have hne0 := hn 0 (by simp)
  have hne1 := hn 1 (by simp)
  by_contra! h
  rcases lt_or_gt_of_ne hne0 with hl | hl
  · have hh : 0 < D 1 := by by_contra! hn1; exact (not_lt_of_ge h) (mul_pos_of_neg_of_neg hl (lt_of_le_of_ne hn1 hne1))
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc (show (0:ℝ) ≤ 1 by norm_num) hd.continuousOn ⟨hl.le,hh.le⟩
    exact hn t ht he
  · have hh : D 1 < 0 := by by_contra! hn1; exact (not_lt_of_ge h) (mul_pos hl (lt_of_le_of_ne hn1 hne1.symm))
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num) hd.continuousOn ⟨hh.le,hl.le⟩
    exact hn t ht he

#print axioms alt_ne_zero
#print axioms alt_same_sign
end
end Flandrin
