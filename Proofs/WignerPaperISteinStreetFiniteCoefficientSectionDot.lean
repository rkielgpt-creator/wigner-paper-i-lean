module

public import WignerPaperISteinStreetBigradedGeneratorsDot
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Finset.Powerset

/-!
# Uniform bounded coefficient sections for all finite downsets

For every subset of a fixed finite family, a linear coefficient section
is obtained from a basis of its span and finite-dimensional continuity.
The finite powerset provides a common operator-norm bound. This is a
fixed-family statement, not an analytic division theorem for families
with continuously varying parameters.
-/

@[expose] public section

noncomputable section

namespace WignerPaperISteinStreet

open Module Set
open scoped BigOperators

variable {I V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

def finiteSubsetSpanDot (v : I → V) (T : Finset I) : Submodule ℝ V :=
  Submodule.span ℝ (Set.range (fun i : T => v i))

def finiteSubsetSynthesisDot (v : I → V) (T : Finset I) :
    (T → ℝ) →ₗ[ℝ] V :=
  Fintype.linearCombination ℝ (fun i : T => v i)

/-- A bounded linear coefficient section exists on the actual subset span,
including the zero subspace. No independence of the original vectors is
required. -/
theorem finite_subset_linear_coefficient_section_dot [FiniteDimensional ℝ V]
    (v : I → V) (T : Finset I) :
    ∃ σ : finiteSubsetSpanDot v T →L[ℝ] (T → ℝ),
      ∀ x : finiteSubsetSpanDot v T, finiteSubsetSynthesisDot v T (σ x) = (x : V) := by
  classical
  let W := finiteSubsetSpanDot v T
  let b := Basis.ofVectorSpace ℝ W
  have hpre : ∀ i : Basis.ofVectorSpaceIndex ℝ W, ∃ c : T → ℝ,
      finiteSubsetSynthesisDot v T c = ((b i : W) : V) := by
    intro i
    have hm : ((b i : W) : V) ∈ Submodule.span ℝ (Set.range (fun j : T => v j)) :=
      (b i).property
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hm
    exact ⟨c, by simpa only [finiteSubsetSynthesisDot, Fintype.linearCombination_apply] using hc⟩
  choose c hc using hpre
  let σ : W →ₗ[ℝ] (T → ℝ) := b.constr ℝ c
  have hσ : (finiteSubsetSynthesisDot v T).comp σ = W.subtype := by
    apply b.ext
    intro i
    change finiteSubsetSynthesisDot v T (σ (b i)) = ((b i : W) : V)
    rw [show σ (b i) = c i from b.constr_basis ℝ c i]
    exact hc i
  refine ⟨σ.toContinuousLinearMap, ?_⟩
  intro x
  change finiteSubsetSynthesisDot v T (σ x) = (x : V)
  exact DFunLike.congr_fun hσ x

/-- The same finite constant bounds a section for every subset of the
fixed finite family, and hence for every degree downset. -/
theorem finite_uniform_coefficient_sections_dot [Fintype I] [FiniteDimensional ℝ V]
    (v : I → V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Finset I,
      ∃ σ : finiteSubsetSpanDot v T →L[ℝ] (T → ℝ), ‖σ‖ ≤ C ∧
        ∀ x : finiteSubsetSpanDot v T, finiteSubsetSynthesisDot v T (σ x) = (x : V) := by
  classical
  have hsections : ∀ T : Finset I, ∃ σ : finiteSubsetSpanDot v T →L[ℝ] (T → ℝ),
      ∀ x : finiteSubsetSpanDot v T, finiteSubsetSynthesisDot v T (σ x) = (x : V) :=
    fun T => finite_subset_linear_coefficient_section_dot v T
  choose σ hσ using hsections
  let C : ℝ := ∑ T ∈ (Finset.univ : Finset I).powerset, ‖σ T‖
  refine ⟨C, Finset.sum_nonneg (fun i _ => (σ i).opNorm_nonneg), fun T => ?_⟩
  refine ⟨σ T, ?_, hσ T⟩
  exact Finset.single_le_sum (fun i _ => (σ i).opNorm_nonneg)
    (Finset.mem_powerset.mpr (Finset.subset_univ T))

theorem finite_uniform_subset_coefficients_dot [Fintype I] [FiniteDimensional ℝ V]
    (v : I → V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T : Finset I) (x : V), x ∈ finiteSubsetSpanDot v T →
      ∃ c : I → ℝ,
        (∀ k, k ∉ T → c k = 0) ∧
        (∑ k : I, c k • v k) = x ∧
        ∀ k, |c k| ≤ C * ‖x‖ := by
  classical
  obtain ⟨C, hC, hsec⟩ := finite_uniform_coefficient_sections_dot v
  refine ⟨C, hC, fun T x hx => ?_⟩
  obtain ⟨σ, hσ, hσid⟩ := hsec T
  let X : finiteSubsetSpanDot v T := ⟨x, hx⟩
  let c : I → ℝ := fun k => if h : k ∈ T then σ X ⟨k, h⟩ else 0
  have hsum : ∑ k : T, σ X k • v k = x := by
    simpa only [finiteSubsetSynthesisDot, Fintype.linearCombination_apply] using hσid X
  refine ⟨c, ?_, ?_, ?_⟩
  · intro k hk
    exact dite_eq_right hk
  · calc
      ∑ k : I, c k • v k = ∑ k ∈ T, c k • v k := by
        symm
        apply Finset.sum_subset (Finset.subset_univ T)
        intro k _ hk
        simp only [c, dite_eq_right hk, zero_smul]
      _ = ∑ k : T, σ X k • v k := by
        rw [← Finset.sum_coe_sort (s := T)]
        apply Finset.sum_congr rfl
        intro k _
        simp only [c, dite_eq_left k.property]
      _ = x := hsum
  · intro k
    by_cases hk : k ∈ T
    · rw [show c k = σ X ⟨k, hk⟩ from dite_eq_left hk]
      calc
        |σ X ⟨k, hk⟩| ≤ ‖σ X‖ := by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm (σ X) (⟨k, hk⟩ : T)
        _ ≤ ‖σ‖ * ‖X‖ := σ.le_opNorm X
        _ ≤ C * ‖x‖ := by
          change ‖σ‖ * ‖x‖ ≤ C * ‖x‖
          exact mul_le_mul_of_nonneg_right hσ (norm_nonneg x)
    · rw [show c k = 0 from dite_eq_right hk, abs_zero]
      exact mul_nonneg hC (norm_nonneg _)

theorem finite_uniform_downset_coefficients_dot [Fintype I] [FiniteDimensional ℝ V]
    (v : I → V) (d : I → ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a b : ℕ) (x : V), x ∈ weightedDownspanDot ℝ v d a b →
      ∃ c : I → ℝ,
        (∀ k, c k ≠ 0 → (d k).1 ≤ a ∧ (d k).2 ≤ b) ∧
        (∑ k : I, c k • v k) = x ∧
        ∀ k, |c k| ≤ C * ‖x‖ := by
  classical
  obtain ⟨C, hC, hcoeff⟩ := finite_uniform_subset_coefficients_dot v
  refine ⟨C, hC, fun a b x hx => ?_⟩
  let T : Finset I := Finset.univ.filter (fun k => (d k).1 ≤ a ∧ (d k).2 ≤ b)
  have hsub : v '' bidegreeDownsetDot d a b ⊆ Set.range (fun i : T => v i) := by
    rintro _ ⟨i, hi, rfl⟩
    exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩, rfl⟩
  have hxT : x ∈ finiteSubsetSpanDot v T := Submodule.span_mono hsub hx
  obtain ⟨c, hzero, hsum, hbound⟩ := hcoeff T x hxT
  refine ⟨c, ?_, hsum, hbound⟩
  intro k hne
  have hk : k ∈ T := by
    by_contra hnot
    exact hne (hzero k hnot)
  exact (Finset.mem_filter.mp hk).2

end WignerPaperISteinStreet

#print axioms WignerPaperISteinStreet.finite_subset_linear_coefficient_section_dot
#print axioms WignerPaperISteinStreet.finite_uniform_coefficient_sections_dot
#print axioms WignerPaperISteinStreet.finite_uniform_subset_coefficients_dot
#print axioms WignerPaperISteinStreet.finite_uniform_downset_coefficients_dot
