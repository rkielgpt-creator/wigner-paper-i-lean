module
public import FixedCountPencil
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.SymplecticGroup

@[expose] public section

/-!
# The matrix hypotheses of the simultaneous reduction

Supplement, Lemma 1.2. Coordinates are ordered (q,p). The convention
for the symplectic matrix J in the manuscript is the negative of
Mathlib's Matrix.J. The bracket below uses the full gradients 2Ax + ℓ.
-/

noncomputable section
namespace Flandrin.FixedCount

open Matrix
open scoped Matrix
variable {d : ℕ} {ι : Type*}

abbrev Phase (d : ℕ) := Fin d ⊕ Fin d → ℝ
abbrev Quad (d : ℕ) := Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ

def Jc (d : ℕ) : Quad d := -Matrix.J (Fin d) ℝ

theorem Jc_transpose (d : ℕ) : (Jc d)ᵀ = -Jc d := by
  rw [Jc, Matrix.transpose_neg, Matrix.J_transpose]

theorem Jc_square (d : ℕ) : Jc d * Jc d = -1 := by
  rw [Jc, neg_mul_neg, Matrix.J_squared]

theorem canonical_skew (x y : Phase d) :
    (Jc d).toBilin' x y = -(Jc d).toBilin' y x := by
  simp only [Matrix.toBilin'_apply']
  have h := Matrix.dotProduct_transpose_mulVec (Jc d) x y
  rw [Jc_transpose, Matrix.neg_mulVec, dotProduct_neg] at h
  exact neg_eq_iff_eq_neg.mp h

theorem canonical_pair (x y : Phase d) :
    (Jc d).toBilin' (Jc d *ᵥ x) y = x ⬝ᵥ y := by
  rw [canonical_skew, Matrix.toBilin'_apply', Matrix.mulVec_mulVec, Jc_square,
    Matrix.neg_mulVec, Matrix.one_mulVec, dotProduct_neg, neg_neg, dotProduct_comm]

theorem canonical_sep (x : Phase d) (h : ∀ y, (Jc d).toBilin' x y = 0) : x = 0 := by
  have he := h (Jc d *ᵥ x)
  rw [canonical_skew, canonical_pair, neg_eq_zero] at he
  exact dotProduct_self_eq_zero.mp he

def affineQuad (A : Quad d) (l : Phase d) (c : ℝ) (x : Phase d) : ℝ :=
  x ⬝ᵥ (A *ᵥ x) + l ⬝ᵥ x + c

def gradient (A : Quad d) (l : Phase d) (x : Phase d) : Phase d :=
  (2:ℝ) • (A *ᵥ x) + l

def PoissonCommute (A : ι → Quad d) (l : ι → Phase d) : Prop :=
  ∀ i j x, gradient (A i) (l i) x ⬝ᵥ (Jc d *ᵥ gradient (A j) (l j) x) = 0

theorem half_gradient (A : Quad d) (l x : Phase d) :
    (Jc d *ᵥ (A *ᵥ x)) + Jc d *ᵥ ((1/2:ℝ) • l) =
      (1/2:ℝ) • (Jc d *ᵥ gradient A l x) := by
  rw [gradient, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    smul_add, smul_smul, show (1/2:ℝ) * 2 = 1 by norm_num, one_smul]

/-- This construction discharges the abstract positivity, common-null and
Hamiltonian identities directly from the matrices in the paper. -/
def matrixPencil (A : ι → Quad d) (l : ι → Phase d)
    (ha : ∀ i, (A i).PosSemidef) (hb : PoissonCommute A l) : Pencil ι (Phase d) where
  ω := (Jc d).toBilin'
  skew := canonical_skew
  sep := canonical_sep
  F i := (Jc d).mulVecLin.comp (A i).mulVecLin
  u i := Jc d *ᵥ ((1/2:ℝ) • l i)
  sym i x y := by
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, canonical_pair]
    have he : (A i)ᵀ = A i := by simpa using (ha i).isHermitian.eq
    rw [dotProduct_comm, dotProduct_comm (A i *ᵥ y)]
    simpa only [he] using Matrix.dotProduct_transpose_mulVec (A i) y x
  pos i x := by
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, canonical_pair]
    rw [dotProduct_comm]
    simpa using (ha i).dotProduct_mulVec_nonneg x
  zero i x hx := by
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, canonical_pair] at hx ⊢
    have he : A i *ᵥ x = 0 := (ha i).dotProduct_mulVec_zero_iff.mp (by
      rw [dotProduct_comm] at hx
      simpa using hx)
    rw [he, Matrix.mulVec_zero]
  br i j x := by
    simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply,
      half_gradient, map_smul, LinearMap.smul_apply, smul_eq_mul, canonical_pair,
      hb i j x, mul_zero]

theorem matrix_polynomial (A : ι → Quad d) (l : ι → Phase d)
    (ha : ∀ i, (A i).PosSemidef) (hb : PoissonCommute A l) (i : ι) (c : ℝ) (x : Phase d) :
    (matrixPencil A l ha hb).polynomial i c x = affineQuad (A i) (l i) c x := by
  simp only [Pencil.polynomial, matrixPencil, LinearMap.comp_apply, Matrix.mulVecLin_apply,
    canonical_pair, affineQuad, smul_dotProduct, smul_eq_mul]
  rw [dotProduct_comm (A i *ᵥ x) x]
  ring

/-- One symplectically orthogonal decomposition and one translation for all
the original affine polynomials. Only the second summand has a linear part. -/
theorem matrix_split [Fintype ι] (A : ι → Quad d) (l : ι → Phase d)
    (ha : ∀ i, (A i).PosSemidef) (hb : PoissonCommute A l) :
    ∃ E N : Submodule ℝ (Phase d), IsCompl E N ∧
      (∀ x ∈ E, ∀ y ∈ N, x ⬝ᵥ (Jc d *ᵥ y) = 0) ∧
      (∀ i, ∀ x ∈ E, ∀ y ∈ N, y ⬝ᵥ (A i *ᵥ x) = 0) ∧
      (∃ t ∈ E, ∀ i c, ∀ x ∈ E, ∀ y ∈ N,
        affineQuad (A i) (l i) c (t + x + y) =
          x ⬝ᵥ (A i *ᵥ x) + affineQuad (A i) (l i) c (t + y)) := by
  let P := matrixPencil A l ha hb
  have hQ (i : ι) (x y : Phase d) : P.ω (P.F i x) y = y ⬝ᵥ (A i *ᵥ x) := by
    change (Jc d).toBilin' (Jc d *ᵥ (A i *ᵥ x)) y = _
    rw [canonical_pair, dotProduct_comm]
  refine ⟨P.osc, P.flat, P.splitting, ?_, ?_, ?_⟩
  · intro x hx y hy
    rw [← Matrix.toBilin'_apply']
    exact P.osc_orthogonal_flat hx hy
  · intro i x hx y hy
    rw [← hQ]
    exact P.no_mixed_terms i hx hy
  · obtain ⟨t,ht,H⟩ := P.split_polynomials
    refine ⟨t,ht,?_⟩
    intro i c x hx y hy
    have h₀ := (H i).2 c 0 y (P.osc.zero_mem) hy
    simp only [add_zero, map_zero, zero_add] at h₀
    rw [← matrix_polynomial A l ha hb, ← matrix_polynomial A l ha hb,
      (H i).2 c x y hx hy, h₀, hQ]

#print axioms matrixPencil
#print axioms matrix_polynomial
#print axioms matrix_split

end Flandrin.FixedCount
