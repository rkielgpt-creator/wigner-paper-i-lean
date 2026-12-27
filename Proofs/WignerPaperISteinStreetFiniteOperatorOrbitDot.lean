module

public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Algebra.Module.LinearMap.End

/-!
# Finite-depth operator-orbit spans

For an arbitrary family of linear endomorphisms, not necessarily finite,
the span of all words of length at most the ambient finite dimension is
invariant under the whole family. Word length is the literal list length;
no assumption of an adapted basis, independent generators, or a finite
operator family is made.
-/

@[expose] public section

noncomputable section

namespace WignerPaperISteinStreet

open Set

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

def linearOrbitApplyDot (w : List (Module.End K V)) (x : V) : V :=
  w.foldr (fun f y => f y) x

def linearOrbitWordSetDot (A : Set (Module.End K V)) (X : Set V) (n : ℕ) : Set V :=
  {y | ∃ w : List (Module.End K V), w.length ≤ n ∧ (∀ f ∈ w, f ∈ A) ∧
    ∃ x ∈ X, linearOrbitApplyDot w x = y}

def linearOrbitWordSpanDot (A : Set (Module.End K V)) (X : Set V) (n : ℕ) :
    Submodule K V :=
  Submodule.span K (linearOrbitWordSetDot A X n)

theorem linear_orbit_word_span_contains_dot (A : Set (Module.End K V)) (X : Set V) (n : ℕ) :
    X ⊆ linearOrbitWordSpanDot A X n := by
  intro x hx
  apply Submodule.subset_span
  exact ⟨[], Nat.zero_le _, by simp, x, hx, rfl⟩

theorem linear_orbit_word_span_mono_dot (A : Set (Module.End K V)) (X : Set V) :
    Monotone (linearOrbitWordSpanDot A X) := by
  intro n m hnm
  apply Submodule.span_mono
  rintro y ⟨w, hw, hword, x, hx, heq⟩
  exact ⟨w, hw.trans hnm, hword, x, hx, heq⟩

theorem linear_orbit_word_span_step_dot (A : Set (Module.End K V)) (X : Set V) (n : ℕ)
    {f : Module.End K V} (hf : f ∈ A) {y : V} (hy : y ∈ linearOrbitWordSpanDot A X n) :
    f y ∈ linearOrbitWordSpanDot A X (n + 1) := by
  have hle : linearOrbitWordSpanDot A X n ≤
      (linearOrbitWordSpanDot A X (n + 1)).comap f := by
    apply Submodule.span_le.mpr
    rintro z ⟨w, hw, hword, x, hx, heq⟩
    change f z ∈ linearOrbitWordSpanDot A X (n + 1)
    apply Submodule.subset_span
    refine ⟨f :: w, Nat.succ_le_succ hw, ?_, x, hx, ?_⟩
    · intro g hg
      rcases List.mem_cons.mp hg with h | h
      · subst g
        exact hf
      · exact hword g h
    · change f (linearOrbitApplyDot w x) = f z
      rw [heq]
  exact hle hy

/-- An invariant submodule containing the initial vectors contains
every word of every length. -/
theorem linear_orbit_word_span_le_of_invariant_dot
    (A : Set (Module.End K V)) (X : Set V) (H : Submodule K V)
    (hX : X ⊆ H) (hA : ∀ f ∈ A, ∀ y ∈ H, f y ∈ H) (n : ℕ) :
    linearOrbitWordSpanDot A X n ≤ H := by
  have hmem : ∀ w : List (Module.End K V), (∀ f ∈ w, f ∈ A) →
      ∀ x ∈ H, linearOrbitApplyDot w x ∈ H := by
    intro w
    induction w with
    | nil =>
      intro _ x hx
      exact hx
    | cons f w ih =>
      intro hword x hx
      have hf : f ∈ A := hword f (by simp)
      have hw : ∀ g ∈ w, g ∈ A := fun g hg => hword g (List.mem_cons_of_mem _ hg)
      change f (linearOrbitApplyDot w x) ∈ H
      exact hA f hf _ (ih hw x hx)
  apply Submodule.span_le.mpr
  rintro _ ⟨w, _, hw, x, hx, rfl⟩
  exact hmem w hw x (hX hx)

theorem linear_orbit_word_span_invariant_of_consecutive_eq_dot
    (A : Set (Module.End K V)) (X : Set V) (n : ℕ)
    (h : linearOrbitWordSpanDot A X n = linearOrbitWordSpanDot A X (n + 1)) :
    ∀ f ∈ A, ∀ y ∈ linearOrbitWordSpanDot A X n, f y ∈ linearOrbitWordSpanDot A X n := by
  intro f hf y hy
  rw [h]
  exact linear_orbit_word_span_step_dot A X n hf hy

/-- Strict increases in word-span depth strictly increase the
finite-dimensional rank. There is a stationary consecutive pair
no later than the ambient dimension. -/
theorem linear_orbit_word_span_early_stable_dot [FiniteDimensional K V]
    (A : Set (Module.End K V)) (X : Set V) :
    ∃ n ≤ Module.finrank K V,
      linearOrbitWordSpanDot A X n = linearOrbitWordSpanDot A X (n + 1) := by
  let D := Module.finrank K V
  by_contra hn
  have hstrict : ∀ n ≤ D, Module.finrank K (linearOrbitWordSpanDot A X n) <
      Module.finrank K (linearOrbitWordSpanDot A X (n + 1)) := by
    intro n hnd
    apply lt_of_not_ge
    intro hle
    have heq := Submodule.eq_of_le_of_finrank_le
      (linear_orbit_word_span_mono_dot A X (Nat.le_succ n)) hle
    exact hn ⟨n, hnd, heq⟩
  have hgrow : ∀ m ≤ D + 1, m ≤ Module.finrank K (linearOrbitWordSpanDot A X m) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact Nat.zero_le _
    | succ m ih =>
      intro hm
      have hmd : m ≤ D := Nat.le_of_succ_le_succ hm
      have hprev := ih (hmd.trans (Nat.le_succ D))
      exact Nat.succ_le_of_lt (hprev.trans_lt (hstrict m hmd))
  exact (Nat.not_succ_le_self D)
    ((hgrow (D + 1) le_rfl).trans (Submodule.finrank_le _))

/-- The span of all words of length at most the ambient dimension is
already the least invariant submodule containing the initial vectors. -/
theorem linear_orbit_word_span_finrank_invariant_dot [FiniteDimensional K V]
    (A : Set (Module.End K V)) (X : Set V) :
    X ⊆ linearOrbitWordSpanDot A X (Module.finrank K V) ∧
      ∀ f ∈ A, ∀ y ∈ linearOrbitWordSpanDot A X (Module.finrank K V),
        f y ∈ linearOrbitWordSpanDot A X (Module.finrank K V) := by
  let D := Module.finrank K V
  obtain ⟨n, hn, heq⟩ := linear_orbit_word_span_early_stable_dot A X
  have hInv := linear_orbit_word_span_invariant_of_consecutive_eq_dot A X n heq
  have hDn : linearOrbitWordSpanDot A X D = linearOrbitWordSpanDot A X n :=
    le_antisymm
      (linear_orbit_word_span_le_of_invariant_dot A X _ (linear_orbit_word_span_contains_dot A X n)
        hInv D)
      (linear_orbit_word_span_mono_dot A X hn)
  refine ⟨linear_orbit_word_span_contains_dot A X D, ?_⟩
  intro f hf y hy
  change y ∈ linearOrbitWordSpanDot A X D at hy
  change f y ∈ linearOrbitWordSpanDot A X D
  rw [hDn] at hy ⊢
  exact hInv f hf y hy

theorem linear_orbit_word_span_stable_after_finrank_dot [FiniteDimensional K V]
    (A : Set (Module.End K V)) (X : Set V) (m : ℕ) (hm : Module.finrank K V ≤ m) :
    linearOrbitWordSpanDot A X m = linearOrbitWordSpanDot A X (Module.finrank K V) := by
  obtain ⟨hX, hA⟩ := linear_orbit_word_span_finrank_invariant_dot A X
  exact le_antisymm (linear_orbit_word_span_le_of_invariant_dot A X _ hX hA m)
    (linear_orbit_word_span_mono_dot A X hm)

end WignerPaperISteinStreet

#print axioms WignerPaperISteinStreet.linear_orbit_word_span_contains_dot
#print axioms WignerPaperISteinStreet.linear_orbit_word_span_mono_dot
#print axioms WignerPaperISteinStreet.linear_orbit_word_span_step_dot
#print axioms WignerPaperISteinStreet.linear_orbit_word_span_le_of_invariant_dot
#print axioms WignerPaperISteinStreet.linear_orbit_word_span_invariant_of_consecutive_eq_dot
#print axioms WignerPaperISteinStreet.linear_orbit_word_span_early_stable_dot
#print axioms WignerPaperISteinStreet.linear_orbit_word_span_finrank_invariant_dot
#print axioms WignerPaperISteinStreet.linear_orbit_word_span_stable_after_finrank_dot
