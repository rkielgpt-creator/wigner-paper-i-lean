module

public import WignerPaperISteinStreetBigradedGeneratorsDot
public import Mathlib.Algebra.Lie.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Finite degree-restricted bracket tables and their anisotropic scaling

The original family may be infinite. Its actual pure bracket words have
coordinatewise additive degrees. The finite downset generators produce
a finite bracket table with the required degree support, independently
of the two positive scales.
-/

@[expose] public section

noncomputable section

namespace WignerPaperISteinStreet

open Set
open scoped BigOperators

variable {I L : Type*} [LieRing L] [LieAlgebra ℝ L]

def bracketDegreeGuardDot (d : I → ℕ × ℕ) (i j k : I) : Prop :=
  (d k).1 ≤ (d i).1 + (d j).1 ∧ (d k).2 ≤ (d i).2 + (d j).2

def gradedBracketTableDot [Fintype I] (v : I → L) (d : I → ℕ × ℕ)
    (c : I → I → I → ℝ) : Prop :=
  (∀ i j k, c i j k ≠ 0 → bracketDegreeGuardDot d i j k) ∧
  (∀ i j, ⁅v i, v j⁆ = ∑ k : I, c i j k • v k)

/-- The selected original words give a finite degree-restricted bracket
table. The hypothesis is the literal closure under bracketing of words,
with no assumption that the vector-space filtration splits. -/
theorem finite_graded_bracket_table_dot [FiniteDimensional ℝ L]
    (v : I → L) (d : I → ℕ × ℕ)
    (hword : ∀ i j : I, ∃ k : I, v k = ⁅v i, v j⁆ ∧ bracketDegreeGuardDot d i j k) :
    ∃ S : Finset I,
      Submodule.span ℝ (Set.range (fun i : S => v i)) = Submodule.span ℝ (Set.range v) ∧
      ∃ c : S → S → S → ℝ,
        gradedBracketTableDot (fun i : S => v i) (fun i : S => d i) c := by
  classical
  obtain ⟨S, hS⟩ := finite_bigraded_span_generators_dot (K:=ℝ) v d
  let w : S → L := fun i => v i
  let deg : S → ℕ × ℕ := fun i => d i
  have hspan : Submodule.span ℝ (Set.range w) = Submodule.span ℝ (Set.range v) := by
    apply le_antisymm
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨(i : I), rfl⟩
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      have hm : v i ∈ weightedDownspanDot ℝ v d (d i).1 (d i).2 :=
        Submodule.subset_span ⟨i, ⟨le_rfl, le_rfl⟩, rfl⟩
      rw [hS (d i).1 (d i).2] at hm
      have hsub : v '' {k | k ∈ S ∧ k ∈ bidegreeDownsetDot d (d i).1 (d i).2} ⊆
          Set.range w := by
        rintro _ ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk.1⟩, rfl⟩
      exact Submodule.span_mono hsub hm
  have hrow : ∀ i j : S, ∃ f : S → ℝ,
      (∀ k, f k ≠ 0 → bracketDegreeGuardDot deg i j k) ∧
      ⁅w i, w j⁆ = ∑ k : S, f k • w k := by
    intro i j
    let a := (deg i).1 + (deg j).1
    let b := (deg i).2 + (deg j).2
    let T : Finset S := Finset.univ.filter (bracketDegreeGuardDot deg i j)
    obtain ⟨k, hk, hd⟩ := hword (i : I) (j : I)
    have hd' : k ∈ bidegreeDownsetDot d a b := hd
    have hm : ⁅w i, w j⁆ ∈ weightedDownspanDot ℝ v d a b := by
      change ⁅v (i : I), v (j : I)⁆ ∈ Submodule.span ℝ (v '' bidegreeDownsetDot d a b)
      rw [← hk]
      exact Submodule.subset_span ⟨k, hd', rfl⟩
    rw [hS a b] at hm
    have hsub : v '' {k | k ∈ S ∧ k ∈ bidegreeDownsetDot d a b} ⊆ w '' (↑T : Set S) := by
      rintro _ ⟨k', hk', rfl⟩
      refine ⟨⟨k', hk'.1⟩, ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk'.2⟩
    have hmT : ⁅w i, w j⁆ ∈ Submodule.span ℝ (w '' (↑T : Set S)) :=
      Submodule.span_mono hsub hm
    obtain ⟨c, hc⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp hmT
    let f : S → ℝ := fun k' => if k' ∈ T then c k' else 0
    refine ⟨f, ?_, ?_⟩
    · intro k' hne
      by_contra hnot
      have hnotT : k' ∉ T := fun ht => hnot (Finset.mem_filter.mp ht).2
      exact hne (ite_eq_right hnotT)
    · calc
        ⁅w i, w j⁆ = ∑ k' ∈ T, c k' • w k' := hc.symm
        _ = ∑ k' ∈ T, f k' • w k' := by
          apply Finset.sum_congr rfl
          intro k' ht
          simp only [f, ite_eq_left ht]
        _ = ∑ k' : S, f k' • w k' := by
          apply Finset.sum_subset (Finset.subset_univ T)
          intro k' _ hnotT
          simp only [f, ite_eq_right hnotT, zero_smul]
  choose c hc hsum using hrow
  exact ⟨S, hspan, c, hc, hsum⟩

def gradedWordWeightDot (d : I → ℕ × ℕ) (δ η : ℝ) (i : I) : ℝ :=
  δ ^ (d i).1 * η ^ (d i).2

def gradedScaledWordDot (v : I → L) (d : I → ℕ × ℕ) (δ η : ℝ) (i : I) : L :=
  gradedWordWeightDot d δ η i • v i

def gradedScaledCoeffDot (d : I → ℕ × ℕ) (c : I → I → I → ℝ)
    (δ η : ℝ) (i j k : I) : ℝ :=
  c i j k * δ ^ ((d i).1 + (d j).1 - (d k).1) *
    η ^ ((d i).2 + (d j).2 - (d k).2)

/-- Every normalized bracket is still an exact finite combination of
the normalized words. Outside the required degree downset, the original
coefficient is zero; no negative exponent or inverse scale is used. -/
theorem graded_scaled_bracket_table_dot [Fintype I]
    (v : I → L) (d : I → ℕ × ℕ) (c : I → I → I → ℝ)
    (htab : gradedBracketTableDot v d c) (δ η : ℝ) (i j : I) :
    ⁅gradedScaledWordDot v d δ η i, gradedScaledWordDot v d δ η j⁆ =
      ∑ k : I, gradedScaledCoeffDot d c δ η i j k • gradedScaledWordDot v d δ η k := by
  classical
  simp only [gradedScaledWordDot, smul_lie, lie_smul, htab.2 i j, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_smul, gradedWordWeightDot, gradedScaledCoeffDot]
  by_cases hz : c i j k = 0
  · simp [hz]
  · have hd := htab.1 i j k hz
    have hδ : δ ^ ((d i).1 + (d j).1 - (d k).1) * δ ^ (d k).1 =
        δ ^ (d i).1 * δ ^ (d j).1 := by
      rw [← pow_add, Nat.sub_add_cancel hd.1, pow_add]
    have hη : η ^ ((d i).2 + (d j).2 - (d k).2) * η ^ (d k).2 =
        η ^ (d i).2 * η ^ (d j).2 := by
      rw [← pow_add, Nat.sub_add_cancel hd.2, pow_add]
    apply congrArg (fun r : ℝ => r • v k)
    calc
      _ = c i j k * (δ ^ (d i).1 * δ ^ (d j).1) * (η ^ (d i).2 * η ^ (d j).2) := by ac_rfl
      _ = _ := by rw [← hδ, ← hη]; ac_rfl

theorem graded_scaled_coeff_abs_dot (d : I → ℕ × ℕ) (c : I → I → I → ℝ)
    (δ η : ℝ) (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (i j k : I) : |gradedScaledCoeffDot d c δ η i j k| ≤ |c i j k| := by
  have hd : ∀ n : ℕ, |δ ^ n| ≤ 1 := fun n => by
    rw [abs_of_nonneg (pow_nonneg hδ.1 _)]
    exact pow_le_one₀ hδ.1 hδ.2
  have he : ∀ n : ℕ, |η ^ n| ≤ 1 := fun n => by
    rw [abs_of_nonneg (pow_nonneg hη.1 _)]
    exact pow_le_one₀ hη.1 hη.2
  simp only [gradedScaledCoeffDot, abs_mul]
  apply (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (he _)).trans
  exact mul_le_of_le_one_right (abs_nonneg _) (hd _)

theorem graded_uniform_scaled_coeff_dot [Fintype I]
    (d : I → ℕ × ℕ) (c : I → I → I → ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ δ η : ℝ, δ ∈ Set.Icc (0 : ℝ) 1 →
      η ∈ Set.Icc (0 : ℝ) 1 → ∀ i j k, |gradedScaledCoeffDot d c δ η i j k| ≤ K := by
  classical
  let K : ℝ := ∑ i : I, ∑ j : I, ∑ k : I, |c i j k|
  refine ⟨K, ?_, ?_⟩
  · exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _
  · intro δ η hδ hη i j k
    apply (graded_scaled_coeff_abs_dot d c δ η hδ hη i j k).trans
    calc
      _ ≤ ∑ l : I, |c i j l| :=
        Finset.single_le_sum (fun l _ => abs_nonneg _) (Finset.mem_univ k)
      _ ≤ ∑ r : I, ∑ l : I, |c i r l| :=
        Finset.single_le_sum (f := fun r : I => ∑ l : I, |c i r l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)
      _ ≤ K :=
        Finset.single_le_sum (f := fun x : I => ∑ r : I, ∑ l : I, |c x r l|)
          (fun _ _ => Finset.sum_nonneg fun _ _ =>
            Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem graded_scaled_span_eq_dot (v : I → L) (d : I → ℕ × ℕ)
    (δ η : ℝ) (hδ : 0 < δ) (hη : 0 < η) :
    Submodule.span ℝ (Set.range (gradedScaledWordDot v d δ η)) =
      Submodule.span ℝ (Set.range v) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    change gradedWordWeightDot d δ η i • v i ∈ Submodule.span ℝ (Set.range v)
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    have hpos : 0 < gradedWordWeightDot d δ η i :=
      mul_pos (pow_pos hδ _) (pow_pos hη _)
    have hm : (gradedWordWeightDot d δ η i)⁻¹ • gradedScaledWordDot v d δ η i ∈
        Submodule.span ℝ (Set.range (gradedScaledWordDot v d δ η)) :=
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    change v i ∈ Submodule.span ℝ (Set.range (gradedScaledWordDot v d δ η))
    simpa only [gradedScaledWordDot, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul] using hm

end WignerPaperISteinStreet

#print axioms WignerPaperISteinStreet.finite_graded_bracket_table_dot
#print axioms WignerPaperISteinStreet.graded_scaled_bracket_table_dot
#print axioms WignerPaperISteinStreet.graded_scaled_coeff_abs_dot
#print axioms WignerPaperISteinStreet.graded_uniform_scaled_coeff_dot
#print axioms WignerPaperISteinStreet.graded_scaled_span_eq_dot
