module

public import WignerPaperISteinStreetFiniteCoefficientSectionDot
public import WignerPaperISteinStreetGradedAdaptedFrameDot

/-!
# Uniform normalized coefficients and explicit high-degree tails

The coefficient bound is in a fixed reference basis coordinate norm.
This avoids requiring a second, possibly incompatible module structure
on the Lie algebra. Positive scales can then vary independently. The
same finite original subfamily is retained for every downset and for all
maximal determinant frames.
-/

@[expose] public section

noncomputable section

namespace WignerPaperISteinStreet

open Module Matrix Set
open scoped Matrix BigOperators

variable {I J L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable [Fintype J] [DecidableEq J]

theorem graded_basis_coord_injective_dot {J L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [Fintype J] [DecidableEq J] (b : Basis J ℝ L) :
    Function.Injective (gradedBasisCoordDot b) := by
  intro x y h
  apply b.repr.injective
  ext i
  exact congrFun h i

theorem graded_coordinate_downset_coefficients_dot [Fintype I]
    (b : Basis J ℝ L) (v : I → L) (d : I → ℕ × ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a r : ℕ) (x : L), x ∈ weightedDownspanDot ℝ v d a r →
      ∃ c : I → ℝ,
        (∀ k, c k ≠ 0 → (d k).1 ≤ a ∧ (d k).2 ≤ r) ∧
        (∑ k : I, c k • v k) = x ∧
        ∀ k, |c k| ≤ C * ‖gradedBasisCoordDot b x‖ := by
  classical
  let u : I → (J → ℝ) := fun k => gradedBasisCoordDot b (v k)
  obtain ⟨C, hC, hcoeff⟩ := finite_uniform_downset_coefficients_dot u d
  refine ⟨C, hC, fun a r x hx => ?_⟩
  have hle : weightedDownspanDot ℝ v d a r ≤
      (weightedDownspanDot ℝ u d a r).comap (gradedBasisCoordDot b) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, hk, rfl⟩
    change gradedBasisCoordDot b (v k) ∈ Submodule.span ℝ (u '' bidegreeDownsetDot d a r)
    exact Submodule.subset_span ⟨k, hk, rfl⟩
  have hxu : gradedBasisCoordDot b x ∈ weightedDownspanDot ℝ u d a r := hle hx
  obtain ⟨c, hguard, hsum, hbound⟩ := hcoeff a r (gradedBasisCoordDot b x) hxu
  refine ⟨c, hguard, ?_, hbound⟩
  apply graded_basis_coord_injective_dot b
  simpa only [map_sum, map_smul, u] using hsum

/-- For an already fixed finite family with exact downset bracket
membership, select the degree-restricted bracket coefficients without
selecting another subfamily. -/
theorem graded_bracket_table_of_downspan_dot [Fintype I]
    (b : Basis J ℝ L) (v : I → L) (d : I → ℕ × ℕ)
    (hbr : ∀ i j, ⁅v i, v j⁆ ∈ weightedDownspanDot ℝ v d
      ((d i).1 + (d j).1) ((d i).2 + (d j).2)) :
    ∃ c : I → I → I → ℝ, gradedBracketTableDot v d c := by
  obtain ⟨_, _, hcoeff⟩ := graded_coordinate_downset_coefficients_dot b v d
  have hrow : ∀ i j, ∃ c : I → ℝ,
      (∀ k, c k ≠ 0 → bracketDegreeGuardDot d i j k) ∧
        (∑ k : I, c k • v k) = ⁅v i, v j⁆ := by
    intro i j
    obtain ⟨c, hguard, hsum, _⟩ := hcoeff ((d i).1 + (d j).1) ((d i).2 + (d j).2)
      (⁅v i, v j⁆) (hbr i j)
    exact ⟨c, hguard, hsum⟩
  choose c hc hsum using hrow
  exact ⟨c, hc, fun i j => (hsum i j).symm⟩

def gradedDownsetScaledCoeffDot (d : I → ℕ × ℕ) (c : I → ℝ)
    (a r : ℕ) (δ η : ℝ) (k : I) : ℝ :=
  c k * δ ^ (a - (d k).1) * η ^ (r - (d k).2)

/-- Exact anisotropic normalization of an arbitrary downset coefficient
expansion, not merely the finitely many bracket-table rows. -/
theorem graded_scaled_downset_expansion_dot [Fintype I]
    (v : I → L) (d : I → ℕ × ℕ) (c : I → ℝ) (a r : ℕ) (δ η : ℝ) (x : L)
    (hguard : ∀ k, c k ≠ 0 → (d k).1 ≤ a ∧ (d k).2 ≤ r)
    (hsum : (∑ k : I, c k • v k) = x) :
    (δ ^ a * η ^ r) • x =
      ∑ k : I, gradedDownsetScaledCoeffDot d c a r δ η k • gradedScaledWordDot v d δ η k := by
  classical
  rw [← hsum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [gradedDownsetScaledCoeffDot, gradedScaledWordDot, gradedWordWeightDot, smul_smul]
  by_cases hz : c k = 0
  · simp [hz]
  · have hd := hguard k hz
    have hδ : δ ^ (a - (d k).1) * δ ^ (d k).1 = δ ^ a := by
      rw [← pow_add, Nat.sub_add_cancel hd.1]
    have hη : η ^ (r - (d k).2) * η ^ (d k).2 = η ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hd.2]
    apply congrArg (fun t : ℝ => t • v k)
    calc
      _ = c k * δ ^ a * η ^ r := by ac_rfl
      _ = _ := by rw [← hδ, ← hη]; ac_rfl

/-- Explicit excess-degree gain for the high Taylor tail. The natural
subtraction automatically gives the correct trivial gain on either
coordinate lying below its fixed finite maximum degree. -/
theorem graded_scaled_downset_coeff_tail_dot
    (d : I → ℕ × ℕ) (c : I → ℝ) (a r A B : ℕ) (δ η M N : ℝ)
    (hδ : δ ∈ Set.Icc (0 : ℝ) 1) (hη : η ∈ Set.Icc (0 : ℝ) 1)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (k : I)
    (hd : (d k).1 ≤ A ∧ (d k).2 ≤ B) (hc : |c k| ≤ M * N) :
    |gradedDownsetScaledCoeffDot d c a r δ η k| ≤
      M * N * δ ^ (a - A) * η ^ (r - B) := by
  have hdp : δ ^ (a - (d k).1) ≤ δ ^ (a - A) :=
    pow_right_anti₀ hδ.1 hδ.2 (Nat.sub_le_sub_left hd.1 a)
  have hep : η ^ (r - (d k).2) ≤ η ^ (r - B) :=
    pow_right_anti₀ hη.1 hη.2 (Nat.sub_le_sub_left hd.2 r)
  simp only [gradedDownsetScaledCoeffDot, abs_mul,
    abs_of_nonneg (pow_nonneg hδ.1 _), abs_of_nonneg (pow_nonneg hη.1 _)]
  exact mul_le_mul
    (mul_le_mul hc hdp (pow_nonneg hδ.1 _) (mul_nonneg hM hN))
    hep (pow_nonneg hη.1 _) (mul_nonneg (mul_nonneg hM hN) (pow_nonneg hδ.1 _))

def gradedUniformFrameTailBoundDot [Fintype I] (b : Basis J ℝ L)
    (v : I → L) (d : I → ℕ × ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ A B : ℕ, (∀ k, (d k).1 ≤ A ∧ (d k).2 ≤ B) →
    ∀ δ η : ℝ, δ ∈ Set.Ioc (0 : ℝ) 1 → η ∈ Set.Ioc (0 : ℝ) 1 →
      ∀ (a r : ℕ) (x : L), x ∈ weightedDownspanDot ℝ v d a r →
        ∀ pick : J → I,
          let w := gradedScaledWordDot v d δ η
          gradedIsMaxFrameDot b w pick → (gradedFrameMatrixDot b w pick).det ≠ 0 →
            ∀ l : J, |gradedFrameCoordDot b w pick ((δ ^ a * η ^ r) • x) l| ≤
              C * ‖gradedBasisCoordDot b x‖ * δ ^ (a - A) * η ^ (r - B)

/-- All normalized Taylor coefficients in their literal degree downsets
have a uniform maximal-frame coordinate bound by their original
reference-coordinate norm, with the excess-degree tail gain. This is
uniform over every maximum determinant frame and both positive scales. -/
theorem graded_uniform_scaled_downset_frame_tail_bound_dot [Fintype I]
    (b : Basis J ℝ L) (v : I → L) (d : I → ℕ × ℕ) :
    gradedUniformFrameTailBoundDot b v d := by
  classical
  obtain ⟨M, hM, hcoeff⟩ := graded_coordinate_downset_coefficients_dot b v d
  let C : ℝ := ∑ _ : I, M
  refine ⟨C, Finset.sum_nonneg (fun _ _ => hM), ?_⟩
  intro A B hD δ η hδ hη a r x hx pick
  let w := gradedScaledWordDot v d δ η
  change gradedIsMaxFrameDot b w pick → (gradedFrameMatrixDot b w pick).det ≠ 0 →
    ∀ l : J, |gradedFrameCoordDot b w pick ((δ ^ a * η ^ r) • x) l| ≤
      C * ‖gradedBasisCoordDot b x‖ * δ ^ (a - A) * η ^ (r - B)
  intro hm hn l
  obtain ⟨c, hguard, hsum, hbound⟩ := hcoeff a r x hx
  have hsc := graded_scaled_downset_expansion_dot v d c a r δ η x hguard hsum
  have ht : ∀ k, |gradedDownsetScaledCoeffDot d c a r δ η k| ≤
      M * ‖gradedBasisCoordDot b x‖ * δ ^ (a - A) * η ^ (r - B) :=
    fun k => graded_scaled_downset_coeff_tail_dot d c a r A B δ η M
      ‖gradedBasisCoordDot b x‖ ⟨hδ.1.le, hδ.2⟩ ⟨hη.1.le, hη.2⟩ hM
      (norm_nonneg _) k (hD k) (hbound k)
  have hw : ∀ k, |gradedFrameCoordDot b w pick (w k) l| ≤ 1 :=
    fun k => graded_frame_word_coord_abs_dot b w pick hm hn k l
  change |gradedFrameCoordDot b w pick ((δ ^ a * η ^ r) • x) l| ≤
    C * ‖gradedBasisCoordDot b x‖ * δ ^ (a - A) * η ^ (r - B)
  rw [hsc, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k : I, M * ‖gradedBasisCoordDot b x‖ * δ ^ (a - A) * η ^ (r - B) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_left (hw k) (abs_nonneg _)).trans
      simpa only [mul_one] using ht k
    _ = _ := by simp only [C, Finset.sum_mul]

/-- One and the same finite original pure-word subset preserves all
original downset spans, gives the exact restricted bracket table,
admits uniform normalized frames, and controls arbitrary original
Taylor coefficients via the explicit tail bound. -/
theorem finite_pure_words_uniform_frame_and_tail_dot [FiniteDimensional ℝ L]
    (b : Basis J ℝ L) (v : I → L) (d : I → ℕ × ℕ)
    (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hword : ∀ i j : I, ∃ k : I, v k = ⁅v i, v j⁆ ∧ bracketDegreeGuardDot d i j k) :
    ∃ S : Finset I,
      (∀ a r, weightedDownspanDot ℝ v d a r =
        weightedDownspanDot ℝ (fun i : S => v i) (fun i : S => d i) a r) ∧
      ∃ c : S → S → S → ℝ,
        gradedBracketTableDot (fun i : S => v i) (fun i : S => d i) c ∧
        gradedUniformFrameBoundDot b (fun i : S => v i) (fun i : S => d i) ∧
        gradedUniformFrameTailBoundDot b (fun i : S => v i) (fun i : S => d i) := by
  classical
  obtain ⟨S, hS⟩ := finite_bigraded_span_generators_dot (K := ℝ) v d
  let w : S → L := fun i => v i
  let deg : S → ℕ × ℕ := fun i => d i
  have hdown : ∀ a r, weightedDownspanDot ℝ v d a r = weightedDownspanDot ℝ w deg a r := by
    intro a r
    have heq : v '' {k | k ∈ S ∧ k ∈ bidegreeDownsetDot d a r} =
        w '' bidegreeDownsetDot deg a r := by
      ext y
      constructor
      · rintro ⟨k, hk, rfl⟩
        exact ⟨⟨k, hk.1⟩, hk.2, rfl⟩
      · rintro ⟨k, hk, rfl⟩
        exact ⟨(k : I), ⟨k.property, hk⟩, rfl⟩
    rw [hS a r]
    exact congrArg (Submodule.span ℝ) heq
  have hspan : Submodule.span ℝ (Set.range w) = ⊤ := by
    refine le_antisymm le_top ?_
    rw [← hv]
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    have hm : v k ∈ weightedDownspanDot ℝ v d (d k).1 (d k).2 :=
      Submodule.subset_span ⟨k, ⟨le_rfl, le_rfl⟩, rfl⟩
    rw [hdown (d k).1 (d k).2] at hm
    have hs : w '' bidegreeDownsetDot deg (d k).1 (d k).2 ⊆ Set.range w := by
      rintro _ ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    exact Submodule.span_mono hs hm
  have hbr : ∀ i j : S, ⁅w i, w j⁆ ∈
      weightedDownspanDot ℝ w deg ((deg i).1 + (deg j).1) ((deg i).2 + (deg j).2) := by
    intro i j
    obtain ⟨k, hk, hd⟩ := hword (i : I) (j : I)
    rw [← hdown ((deg i).1 + (deg j).1) ((deg i).2 + (deg j).2)]
    change ⁅v (i : I), v (j : I)⁆ ∈ Submodule.span ℝ (v ''
      bidegreeDownsetDot d ((deg i).1 + (deg j).1) ((deg i).2 + (deg j).2))
    rw [← hk]
    exact Submodule.subset_span ⟨k, hd, rfl⟩
  obtain ⟨c, hc⟩ := graded_bracket_table_of_downspan_dot b w deg hbr
  exact ⟨S, hdown, c, hc, graded_uniform_adapted_frame_dot b w deg c hspan hc,
    graded_uniform_scaled_downset_frame_tail_bound_dot b w deg⟩

end WignerPaperISteinStreet

#print axioms WignerPaperISteinStreet.graded_basis_coord_injective_dot
#print axioms WignerPaperISteinStreet.graded_coordinate_downset_coefficients_dot
#print axioms WignerPaperISteinStreet.graded_bracket_table_of_downspan_dot
#print axioms WignerPaperISteinStreet.graded_scaled_downset_expansion_dot
#print axioms WignerPaperISteinStreet.graded_scaled_downset_coeff_tail_dot
#print axioms WignerPaperISteinStreet.graded_uniform_scaled_downset_frame_tail_bound_dot
#print axioms WignerPaperISteinStreet.finite_pure_words_uniform_frame_and_tail_dot
