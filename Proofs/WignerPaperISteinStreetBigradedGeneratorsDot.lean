module

public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Union

/-!
# Finite downset generators for a bidegree filtration

A family of vectors in a Noetherian module, with arbitrary nonnegative
integer bidegrees, has a single finite subfamily generating every downset
span. No splitting of the filtration or adapted basis is assumed.
-/

@[expose] public section

noncomputable section

namespace WignerPaperISteinStreet

open Set

variable {R V I : Type*} [Ring R] [AddCommGroup V] [Module R V]

theorem monotone_submodule_eventually_constant_dot [IsNoetherian R V]
    (F : ℕ → Submodule R V) (hF : Monotone F) :
    ∃ N, ∀ n, N ≤ n → F n = F N := by
  obtain ⟨N, hN⟩ :=
    (monotone_stabilizes_iff_noetherian.mpr
      (inferInstance : IsNoetherian R V)) (⟨F, hF⟩ : ℕ →o Submodule R V)
  exact ⟨N, fun n hn => (hN n hn).symm⟩

theorem bigraded_monotone_grid_dot [IsNoetherian R V]
    (F : ℕ → ℕ → Submodule R V)
    (ha : ∀ b, Monotone (fun a => F a b))
    (hb : ∀ a, Monotone (F a)) :
    ∃ A B : ℕ, ∀ a b, F a b = F (min a A) (min b B) := by
  classical
  let G : ℕ → Submodule R V := fun a => ⨆ b, F a b
  have hG : Monotone G := by
    intro a a' haa'
    change (⨆ b, F a b) ≤ ⨆ b, F a' b
    exact iSup_le fun b => le_iSup_of_le b (ha b haa')
  obtain ⟨N, hN⟩ := monotone_submodule_eventually_constant_dot G hG
  obtain ⟨M, hM⟩ := monotone_submodule_eventually_constant_dot (F N) (hb N)
  have hGN : G N = F N M := by
    change (⨆ b, F N b) = F N M
    apply le_antisymm
    · apply iSup_le
      intro b
      by_cases h : b ≤ M
      · exact hb N h
      · exact le_of_eq (hM b (le_of_not_ge h))
    · exact le_iSup (F N) M
  have hplateau : ∀ a b, N ≤ a → M ≤ b → F a b = F N M := by
    intro a b hNa hMb
    apply le_antisymm
    · calc
        F a b ≤ G a := le_iSup (F a) b
        _ = G N := hN a hNa
        _ = F N M := hGN
    · exact (ha M hNa).trans (hb a hMb)
  have hFirst : ∀ b : ℕ, ∃ A, ∀ a, A ≤ a → F a b = F A b :=
    fun b => monotone_submodule_eventually_constant_dot (fun a => F a b) (ha b)
  have hSecond : ∀ a : ℕ, ∃ B, ∀ b, B ≤ b → F a b = F a B :=
    fun a => monotone_submodule_eventually_constant_dot (F a) (hb a)
  choose α hα using hFirst
  choose β hβ using hSecond
  let A := max N ((Finset.range M).sup α)
  let B := max M ((Finset.range N).sup β)
  have hNA : N ≤ A := le_max_left _ _
  have hMB : M ≤ B := le_max_left _ _
  have hAL : ∀ a b, A ≤ a → F a b = F A b := by
    intro a b hAa
    by_cases h : b < M
    · have hαA : α b ≤ A := by
        exact (Finset.le_sup (f := α) (Finset.mem_range.mpr h)).trans (le_max_right _ _)
      exact (hα b a (hαA.trans hAa)).trans (hα b A hαA).symm
    · have hMb : M ≤ b := le_of_not_gt h
      exact (hplateau a b (hNA.trans hAa) hMb).trans (hplateau A b hNA hMb).symm
  have hBL : ∀ a b, B ≤ b → F a b = F a B := by
    intro a b hBb
    by_cases h : a < N
    · have hβB : β a ≤ B := by
        exact (Finset.le_sup (f := β) (Finset.mem_range.mpr h)).trans (le_max_right _ _)
      exact (hβ a b (hβB.trans hBb)).trans (hβ a B hβB).symm
    · have hNa : N ≤ a := le_of_not_gt h
      exact (hplateau a b hNa (hMB.trans hBb)).trans (hplateau a B hNa hMB).symm
  refine ⟨A, B, fun a b => ?_⟩
  have h1 : F a b = F (min a A) b := by
    by_cases h : a ≤ A
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      exact hAL a b (le_of_not_ge h)
  have h2 : F (min a A) b = F (min a A) (min b B) := by
    by_cases h : b ≤ B
    · rw [min_eq_left h]
    · rw [min_eq_right (le_of_not_ge h)]
      exact hBL (min a A) b (le_of_not_ge h)
  exact h1.trans h2

/-- A finite subfamily can be selected from the original index set, rather
than merely choosing abstract generators of its span. -/
theorem finite_original_span_generators_dot [IsNoetherian R V]
    (v : I → V) (T : Set I) :
    ∃ S : Finset I, (↑S : Set I) ⊆ T ∧
      Submodule.span R (v '' T) = Submodule.span R (v '' (↑S : Set I)) := by
  classical
  let sp : I → Submodule R V := fun i => Submodule.span R {v i}
  have hsup : sSup (sp '' T) = Submodule.span R (v '' T) := by
    apply le_antisymm
    · apply sSup_le
      rintro _ ⟨i, hi, rfl⟩
      apply Submodule.span_mono
      intro x hx
      have hx' : x = v i := Set.mem_singleton_iff.mp hx
      exact ⟨i, hi, hx'.symm⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      have hle : sp i ≤ sSup (sp '' T) := le_sSup ⟨i, hi, rfl⟩
      exact hle (Submodule.mem_span_singleton_self (v i))
  have hc : IsCompactElement (Submodule.span R (v '' T)) :=
    (Submodule.fg_iff_compact _).mp (IsNoetherian.noetherian _)
  rw [isCompactElement_iff_exists_le_sSup_of_le_sSup] at hc
  obtain ⟨t, ht, hle⟩ := hc (sp '' T) (le_of_eq hsup.symm)
  obtain ⟨S, hST, hSt⟩ := Finset.subset_set_image_iff.mp ht
  refine ⟨S, hST, le_antisymm ?_ ?_⟩
  · apply hle.trans
    rw [← hSt]
    apply Finset.sup_le
    intro P hP
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hP
    change sp i ≤ Submodule.span R (v '' (↑S : Set I))
    apply Submodule.span_mono
    intro x hx
    have hx' : x = v i := Set.mem_singleton_iff.mp hx
    exact ⟨i, hi, hx'.symm⟩
  · apply Submodule.span_mono
    exact Set.image_mono hST

def bidegreeDownsetDot (deg : I → ℕ × ℕ) (a b : ℕ) : Set I :=
  {i | (deg i).1 ≤ a ∧ (deg i).2 ≤ b}

def weightedDownspanDot (R : Type*) [Ring R] [Module R V]
    (v : I → V) (deg : I → ℕ × ℕ) (a b : ℕ) : Submodule R V :=
  Submodule.span R (v '' bidegreeDownsetDot deg a b)

theorem finite_bigraded_span_generators_of_noetherian_dot [IsNoetherian R V]
    (v : I → V) (deg : I → ℕ × ℕ) :
    ∃ S : Finset I, ∀ a b : ℕ,
      weightedDownspanDot R v deg a b =
        Submodule.span R (v '' {i | i ∈ S ∧ i ∈ bidegreeDownsetDot deg a b}) := by
  classical
  let F : ℕ → ℕ → Submodule R V := weightedDownspanDot R v deg
  have ha : ∀ b, Monotone (fun a => F a b) := by
    intro b a a' haa'
    change Submodule.span R (v '' bidegreeDownsetDot deg a b) ≤
      Submodule.span R (v '' bidegreeDownsetDot deg a' b)
    apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    change (deg i).1 ≤ a ∧ (deg i).2 ≤ b at hi
    exact ⟨i, ⟨hi.1.trans haa', hi.2⟩, rfl⟩
  have hb : ∀ a, Monotone (F a) := by
    intro a b b' hbb'
    change Submodule.span R (v '' bidegreeDownsetDot deg a b) ≤
      Submodule.span R (v '' bidegreeDownsetDot deg a b')
    apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    change (deg i).1 ≤ a ∧ (deg i).2 ≤ b at hi
    exact ⟨i, ⟨hi.1, hi.2.trans hbb'⟩, rfl⟩
  obtain ⟨A, B, hclip⟩ := bigraded_monotone_grid_dot F ha hb
  have hsel : ∀ a b : ℕ, ∃ S : Finset I,
      (↑S : Set I) ⊆ bidegreeDownsetDot deg a b ∧
        F a b = Submodule.span R (v '' (↑S : Set I)) :=
    fun a b => finite_original_span_generators_dot v (bidegreeDownsetDot deg a b)
  choose sel hselSub hselEq using hsel
  let S := (Finset.range (A + 1)).biUnion
    (fun a => (Finset.range (B + 1)).biUnion (sel a))
  refine ⟨S, fun a b => ?_⟩
  let a' := min a A
  let b' := min b B
  have hS : ∀ i ∈ sel a' b', i ∈ S := by
    intro i hi
    apply Finset.mem_biUnion.mpr
    refine ⟨a', Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)), ?_⟩
    exact Finset.mem_biUnion.mpr
      ⟨b', Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right _ _)), hi⟩
  apply le_antisymm
  · calc
      weightedDownspanDot R v deg a b = F a' b' := hclip a b
      _ = Submodule.span R (v '' (↑(sel a' b') : Set I)) := hselEq a' b'
      _ ≤ Submodule.span R (v '' {i | i ∈ S ∧ i ∈ bidegreeDownsetDot deg a b}) := by
        apply Submodule.span_mono
        rintro _ ⟨i, hi, rfl⟩
        have hd := hselSub a' b' hi
        change (deg i).1 ≤ a' ∧ (deg i).2 ≤ b' at hd
        exact ⟨i, ⟨hS i hi, ⟨hd.1.trans (min_le_left _ _), hd.2.trans (min_le_left _ _)⟩⟩, rfl⟩
  · change Submodule.span R (v '' {i | i ∈ S ∧ i ∈ bidegreeDownsetDot deg a b}) ≤
      Submodule.span R (v '' bidegreeDownsetDot deg a b)
    apply Submodule.span_mono
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨i, hi.2, rfl⟩

/-- Finite-dimensional fixed-curve Lie algebra coefficient case. The
arbitrary original family may contain repeated vectors and degrees. -/
theorem finite_bigraded_span_generators_dot {K : Type*} [DivisionRing K] [Module K V]
    [FiniteDimensional K V] (v : I → V) (deg : I → ℕ × ℕ) :
    ∃ S : Finset I, ∀ a b : ℕ,
      weightedDownspanDot K v deg a b =
        Submodule.span K (v '' {i | i ∈ S ∧ i ∈ bidegreeDownsetDot deg a b}) := by
  let : IsNoetherian K V := IsNoetherian.iff_fg.mpr (inferInstance : Module.Finite K V)
  exact finite_bigraded_span_generators_of_noetherian_dot v deg

/-- Each original vector is generated by selected vectors whose two
degree coordinates are at most its own. -/
theorem finite_bigraded_span_member_generators_dot {K : Type*} [DivisionRing K]
    [Module K V] [FiniteDimensional K V] (v : I → V) (deg : I → ℕ × ℕ) :
    ∃ S : Finset I, ∀ i : I, v i ∈
      Submodule.span K (v '' {j | j ∈ S ∧
        (deg j).1 ≤ (deg i).1 ∧ (deg j).2 ≤ (deg i).2}) := by
  obtain ⟨S, hS⟩ := finite_bigraded_span_generators_dot (K:=K) v deg
  refine ⟨S, fun i => ?_⟩
  change v i ∈ Submodule.span K
    (v '' {j | j ∈ S ∧ j ∈ bidegreeDownsetDot deg (deg i).1 (deg i).2})
  rw [← hS (deg i).1 (deg i).2]
  exact Submodule.subset_span ⟨i, ⟨le_rfl, le_rfl⟩, rfl⟩

end WignerPaperISteinStreet

#print axioms WignerPaperISteinStreet.monotone_submodule_eventually_constant_dot
#print axioms WignerPaperISteinStreet.bigraded_monotone_grid_dot
#print axioms WignerPaperISteinStreet.finite_original_span_generators_dot
#print axioms WignerPaperISteinStreet.finite_bigraded_span_generators_of_noetherian_dot
#print axioms WignerPaperISteinStreet.finite_bigraded_span_generators_dot
#print axioms WignerPaperISteinStreet.finite_bigraded_span_member_generators_dot
