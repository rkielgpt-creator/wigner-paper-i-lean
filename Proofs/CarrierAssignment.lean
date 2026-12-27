module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

/-!
# Strict assignment for the cross block

OUR-ADAPTATION of Ryan Kielhorn's Wigner project, Paper I,
`unbounded.tex` 365–371 (ub:amplify). The two possible signs of the
mixed derivative yield the two rectangle inequalities below. We prove
the finite assignment step starting from either strict inequality.
-/

namespace Wigner.NegativeCorrection
open Equiv Finset

variable {N : ℕ} (D : Fin N → Fin N → ℝ)

/-- Exchanging the columns assigned to two rows changes only their two
summands. A strict gain on that rectangle gives a strict total gain. -/
theorem assignment_swap_lt (σ : Perm (Fin N)) {i j : Fin N} (hij : i < j)
    (h : D i (σ i) + D j (σ j) < D i (σ j) + D j (σ i)) :
    (∑ a, D a (σ a)) < ∑ a, D a ((σ * swap i j) a) := by
  rw [← sum_add_sum_compl {i, j} (fun a => D a (σ a)),
    ← sum_add_sum_compl {i, j} (fun a => D a ((σ * swap i j) a)),
    sum_pair hij.ne, sum_pair hij.ne]
  apply add_lt_add_of_lt_of_le
  · simpa only [Perm.mul_apply, swap_apply_left, swap_apply_right] using h
  · apply le_of_eq
    refine sum_congr rfl fun a ha => ?_
    simp only [mem_compl, mem_insert, mem_singleton, not_or] at ha
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne ha.1 ha.2]

/-- If the ordered matching wins on every rectangle, the identity is
the unique maximizer. A maximizing permutation cannot have an inversion. -/
theorem assignment_lt_identity
    (h : ∀ ⦃i j k l : Fin N⦄, i < j → k < l → D i l + D j k < D i k + D j l)
    (σ : Perm (Fin N)) (hσ : σ ≠ 1) :
    (∑ i, D i (σ i)) < ∑ i, D i i := by
  let score (ρ : Perm (Fin N)) := ∑ i, D i (ρ i)
  have sorted (ρ : Perm (Fin N)) (hρ : ∀ τ, score τ ≤ score ρ) : ρ = 1 := by
    apply ρ.monotone_iff.mp
    refine monotone_iff_forall_lt.mpr fun i j hij => le_of_not_gt fun hinv => ?_
    exact (hρ (ρ * swap i j)).not_gt (assignment_swap_lt D ρ hij (h hij hinv))
  obtain ⟨ρ, _, hρ⟩ := exists_max_image univ score univ_nonempty
  have hmax (τ) := hρ τ (mem_univ _)
  rw [sorted ρ hmax] at hmax
  exact lt_of_not_ge fun hle => hσ (sorted σ fun τ => (hmax τ).trans hle)

/-- For the opposite sign, reverse the column order. -/
theorem assignment_lt_reverse
    (h : ∀ ⦃i j k l : Fin N⦄, i < j → k < l → D i k + D j l < D i l + D j k)
    (σ : Perm (Fin N)) (hσ : σ ≠ Fin.revPerm) :
    (∑ i, D i (σ i)) < ∑ i, D i i.rev := by
  have hn : Fin.revPerm * σ ≠ 1 := by
    intro he
    apply hσ
    apply Equiv.ext
    intro i
    simpa only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev, Perm.one_apply]
      using congrArg Fin.rev (congrArg (fun ρ : Perm (Fin N) => ρ i) he)
  simpa only [Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev] using
    assignment_lt_identity (fun i k => D i k.rev)
      (fun _ _ _ _ hij hkl => h hij (Fin.rev_strictAnti hkl)) (Fin.revPerm * σ) hn

/-- The unique winning permutation in the determinant expansion, for
either strict rectangle sign and every list length. -/
theorem exists_strict_assignment
    (h : (∀ ⦃i j k l : Fin N⦄, i < j → k < l → D i l + D j k < D i k + D j l) ∨
         (∀ ⦃i j k l : Fin N⦄, i < j → k < l → D i k + D j l < D i l + D j k)) :
    ∃ ρ : Perm (Fin N), ∀ σ : Perm (Fin N), σ ≠ ρ →
      (∑ i, D i (σ i)) < ∑ i, D i (ρ i) := by
  rcases h with h | h
  · exact ⟨1, assignment_lt_identity D h⟩
  · exact ⟨Fin.revPerm, assignment_lt_reverse D h⟩

#print axioms assignment_swap_lt
#print axioms assignment_lt_identity
#print axioms assignment_lt_reverse
#print axioms exists_strict_assignment
end Wigner.NegativeCorrection
