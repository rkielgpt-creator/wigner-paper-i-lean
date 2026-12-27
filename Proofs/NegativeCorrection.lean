module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SesquilinearForm.Basic

@[expose] public section

/-!
# The finite negative-index correction

OUR-ADAPTATION of the algebra in §2 of the project's 2026-12-25
`wigner-complete-continuous-epigraph-infinite-index` (f1b6bae7), used again
on a restricted test space in §2 of `wigner-unbounded-planar-convex-infinite-index-classification`
(1c8e5a25). The original synthesis is the width-dependent Gaussian choice of
negative basis. The argument below concerns a single such basis in an arbitrary
complex vector space, with the Wigner convention of linearity in the first slot.
No continuity, completion or nondegeneracy of the original form is needed.
-/

noncomputable section

open scoped ComplexConjugate

namespace Wigner.NegativeCorrection

variable {E : Type*} [AddCommGroup E] [Module ℂ E] {k : ℕ}
variable {B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ} {e : Fin k → E}

/-- No independent family of size `k+1` spans a strictly negative subspace. -/
def IndexLE (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (k : ℕ) : Prop :=
  ∀ v : Fin (k + 1) → E, LinearIndependent ℂ v →
    ¬ ∀ x ∈ Submodule.span ℂ (Set.range v), x ≠ 0 → (B x x).re < 0

/-- The diagonal expansion on an orthogonal family. -/
theorem orthogonal_sum {ι : Type*} [Fintype ι] {v : ι → E}
    (ho : B.IsOrthoᵢ v) (c : ι → ℂ) :
    (B (∑ i, c i • v i) (∑ i, c i • v i)).re =
      ∑ i, Complex.normSq (c i) * (B (v i) (v i)).re := by
  have hpair (i : ι) : B (v i) (∑ j, c j • v j) = conj (c i) * B (v i) (v i) := by
    simp only [map_sum, map_smulₛₗ, smul_eq_mul]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hji
    rw [LinearMap.isOrthoᵢ_def.mp ho i j (Ne.symm hji), mul_zero]
  rw [B.map_sum₂, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hpair, ← mul_assoc,
    Complex.mul_conj, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- A negative diagonal and pairwise orthogonality suffice for strict negativity
on the whole span, even for a degenerate ambient form. -/
theorem negative_span {ι : Type*} [Fintype ι] {v : ι → E}
    (ho : B.IsOrthoᵢ v) (hn : ∀ i, (B (v i) (v i)).re < 0)
    (x : E) (hx : x ∈ Submodule.span ℂ (Set.range v)) (hx0 : x ≠ 0) :
    (B x x).re < 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx
  obtain ⟨i, hi, hci⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx0
  have hne : c i ≠ 0 := fun h => hci (by rw [h, zero_smul])
  rw [orthogonal_sum ho]
  exact Finset.sum_neg'
    (fun j _ => mul_nonpos_of_nonneg_of_nonpos (Complex.normSq_nonneg _) (hn j).le)
    ⟨i, hi, mul_neg_of_pos_of_neg (Complex.normSq_pos.mpr hne) (hn i)⟩

/-- Append a hypothetical strictly negative orthogonal vector. This gives
a forbidden independent family of dimension `k+1`, including when `k = 0`. -/
theorem complement_nonneg (hB : ∀ u v, B v u = conj (B u v)) (hk : IndexLE B k)
    (he : ∀ i j, B (e i) (e j) = if i = j then -1 else 0)
    (x : E) (hx : ∀ i, B x (e i) = 0) : 0 ≤ (B x x).re := by
  by_contra! hneg
  let v : Fin (k + 1) → E := Fin.cons x e
  have ho : B.IsOrthoᵢ v := by
    rw [LinearMap.isOrthoᵢ_def]
    intro i j hij
    cases i using Fin.cases <;> cases j using Fin.cases
    · exact (hij rfl).elim
    · exact hx _
    · simp only [v, Fin.cons_succ, Fin.cons_zero, hB x, hx, map_zero]
    · simp only [ne_eq, Fin.succ_inj] at hij
      simp [v, he, hij]
  have hn : ∀ i, (B (v i) (v i)).re < 0 := by
    intro i
    cases i using Fin.cases
    · exact hneg
    · simp [v, he]
  have hli : LinearIndependent ℂ v :=
    LinearMap.linearIndependent_of_isOrthoᵢ ho fun i hi => by
      have h := hn i
      rw [hi, Complex.zero_re] at h
      exact lt_irrefl _ h
  exact hk v hli (negative_span ho hn)

/-- Add the rank-one squares of the functionals `u ↦ B u (e i)`. -/
def corrected (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (e : Fin k → E) : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ :=
  B + ∑ i, (B.flip (e i)).smulRight ((starRingEnd ℂ).toSemilinearMap.comp (B.flip (e i)))

theorem corrected_apply (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (e : Fin k → E) (u v : E) :
    corrected B e u v = B u v + ∑ i, B u (e i) * conj (B v (e i)) := by
  simp only [corrected, LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smulRight_apply,
    LinearMap.smul_apply, LinearMap.flip_apply, LinearMap.comp_apply,
    RingHom.coe_toSemilinearMap, smul_eq_mul]

theorem corrected_hermitian (hB : ∀ u v, B v u = conj (B u v)) (e : Fin k → E) (u v : E) :
    corrected B e v u = conj (corrected B e u v) := by
  rw [corrected_apply, corrected_apply, hB u v, map_add, map_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul, starRingEnd_self_apply, mul_comm]

/-- Exact real diagonal of the correction. -/
theorem corrected_re (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (e : Fin k → E) (u : E) :
    (corrected B e u u).re = (B u u).re + ∑ i, Complex.normSq (B u (e i)) := by
  simp only [corrected_apply, Complex.add_re, Complex.re_sum, Complex.mul_conj, Complex.ofReal_re]

/-- Remove the negative component. The plus sign arises from the negative Gram matrix. -/
def remainder (B : E →ₗ[ℂ] E →ₗ⋆[ℂ] ℂ) (e : Fin k → E) (u : E) : E :=
  u + ∑ i, B u (e i) • e i

theorem remainder_orthogonal (he : ∀ i j, B (e i) (e j) = if i = j then -1 else 0)
    (u : E) (j : Fin k) : B (remainder B e u) (e j) = 0 := by
  simp [remainder, LinearMap.sum_apply, he, mul_ite]

/-- The corrected form is the original pairing of the two orthogonal remainders. -/
theorem corrected_eq_remainder (hB : ∀ u v, B v u = conj (B u v))
    (he : ∀ i j, B (e i) (e j) = if i = j then -1 else 0) (u v : E) :
    corrected B e u v = B (remainder B e u) (remainder B e v) := by
  have hr : B (remainder B e u) (remainder B e v) = B (remainder B e u) v := by
    change B (remainder B e u) (v + ∑ i, B v (e i) • e i) = B (remainder B e u) v
    rw [map_add, map_sum]
    simp only [map_smulₛₗ, remainder_orthogonal he u, smul_zero, Finset.sum_const_zero, add_zero]
  rw [hr, corrected_apply]
  simp only [remainder, map_add, LinearMap.add_apply, B.map_sum₂, map_smul,
    LinearMap.smul_apply, smul_eq_mul, hB v]

theorem corrected_nonneg (hB : ∀ u v, B v u = conj (B u v)) (hk : IndexLE B k)
    (he : ∀ i j, B (e i) (e j) = if i = j then -1 else 0) (u : E) :
    0 ≤ (corrected B e u u).re := by
  rw [corrected_eq_remainder hB he]
  exact complement_nonneg hB hk he _ (remainder_orthogonal he u)

end Wigner.NegativeCorrection
