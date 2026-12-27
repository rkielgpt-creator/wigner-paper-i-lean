module

public import WignerPaperISteinStreetGradedBracketTableDot
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Fintype.EquivFin

/-!
# Uniform maximal-determinant frames in arbitrary finite dimension

For a finite degree-restricted bracket family, normalize each generator
by its two scale powers. A maximum absolute determinant frame gives
coordinates of all normalized generators bounded by one. Exact scaled
bracket coefficients therefore give uniform structure constants in this
frame, with no relation imposed between the two positive scales.
-/

@[expose] public section

noncomputable section

namespace WignerPaperISteinStreet
open Module

open Matrix Set
open scoped Matrix BigOperators

variable {I J L : Type*} [LieRing L] [LieAlgebra ℝ L]
variable [Fintype J] [DecidableEq J]

def gradedBasisCoordDot (b : Basis J ℝ L) : L →ₗ[ℝ] (J → ℝ) where
  toFun x j := b.repr x j
  map_add' x y := by
    ext j
    simp
  map_smul' r x := by
    ext j
    simp

def gradedFrameMatrixDot (b : Basis J ℝ L) (v : I → L) (pick : J → I) :
    Matrix J J ℝ := b.toMatrix (fun j => v (pick j))

def gradedIsMaxFrameDot (b : Basis J ℝ L) (v : I → L) (pick : J → I) : Prop :=
  ∀ p : J → I, |(gradedFrameMatrixDot b v p).det| ≤ |(gradedFrameMatrixDot b v pick).det|

def gradedFrameCoordDot (b : Basis J ℝ L) (v : I → L) (pick : J → I) :
    L →ₗ[ℝ] (J → ℝ) :=
  (Matrix.mulVecLin (gradedFrameMatrixDot b v pick)⁻¹).comp (gradedBasisCoordDot b)

theorem graded_frame_exists_of_span_top_dot [FiniteDimensional ℝ L]
    (b : Basis J ℝ L) (v : I → L) (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ pick : J → I, (gradedFrameMatrixDot b v pick).det ≠ 0 := by
  classical
  let : IsNoetherian ℝ L := IsNoetherian.iff_fg.mpr (inferInstance : Module.Finite ℝ L)
  have htop : ⊤ ≤ Submodule.span ℝ (Set.range v) := le_of_eq hv.symm
  let T : Set L := (linearIndepOn_empty ℝ (id : L → L)).extend
    (Set.empty_subset (Set.range v))
  let b0 : Basis T ℝ L := Basis.ofSpan htop
  let : Fintype T := IsNoetherian.fintypeBasisIndex b0
  have hcard : Fintype.card T = Fintype.card J :=
    (Module.finrank_eq_card_basis b0).symm.trans (Module.finrank_eq_card_basis b)
  let e : T ≃ J := Fintype.equivOfCardEq hcard
  let b' : Basis J ℝ L := b0.reindex e
  have hmem : ∀ j : J, ∃ i : I, v i = b' j := by
    intro j
    change b0.reindex e j ∈ Set.range v
    rw [Basis.reindex_apply]
    exact Basis.ofSpan_subset htop ⟨e.symm j, rfl⟩
  choose pick hpick using hmem
  have hmat : gradedFrameMatrixDot b v pick = b.toMatrix b' := by
    ext i j
    change b.repr (v (pick j)) i = b.repr (b' j) i
    rw [hpick j]
  refine ⟨pick, ?_⟩
  rw [hmat]
  exact Matrix.det_ne_zero_of_right_inverse (b.toMatrix_mul_toMatrix_flip b')

theorem graded_exists_max_frame_dot [Fintype I] [FiniteDimensional ℝ L]
    (b : Basis J ℝ L) (v : I → L) (hv : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ pick : J → I, gradedIsMaxFrameDot b v pick ∧ (gradedFrameMatrixDot b v pick).det ≠ 0 := by
  classical
  obtain ⟨p0, hp0⟩ := graded_frame_exists_of_span_top_dot b v hv
  let : Nonempty (J → I) := ⟨p0⟩
  obtain ⟨pick, _, hm⟩ := Finset.exists_max_image
    (Finset.univ : Finset (J → I)) (fun p => |(gradedFrameMatrixDot b v p).det|)
    Finset.univ_nonempty
  have h : gradedIsMaxFrameDot b v pick := fun p => hm p (Finset.mem_univ _)
  exact ⟨pick, h, abs_pos.mp ((abs_pos.mpr hp0).trans_le (h p0))⟩

theorem graded_frame_coord_apply_dot (b : Basis J ℝ L) (v : I → L) (pick : J → I) (x : L) :
    gradedFrameCoordDot b v pick x =
      (gradedFrameMatrixDot b v pick)⁻¹ *ᵥ gradedBasisCoordDot b x := rfl

theorem graded_frame_coord_reconstruct_dot
    (b : Basis J ℝ L) (v : I → L) (pick : J → I)
    (hn : (gradedFrameMatrixDot b v pick).det ≠ 0) (x : L) :
    gradedFrameMatrixDot b v pick *ᵥ gradedFrameCoordDot b v pick x = gradedBasisCoordDot b x := by
  rw [graded_frame_coord_apply_dot, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn), Matrix.one_mulVec]

omit [Fintype J] [DecidableEq J] in
theorem graded_frame_update_dot [Fintype J] [DecidableEq J] (b : Basis J ℝ L) (v : I → L) (pick : J → I)
    (i : J) (j : I) :
    (gradedFrameMatrixDot b v pick).updateCol i (gradedBasisCoordDot b (v j)) =
      gradedFrameMatrixDot b v (Function.update pick i j) := by
  ext a d
  by_cases hd : d = i
  · subst d
    simp [gradedFrameMatrixDot, gradedBasisCoordDot, Basis.toMatrix_apply]
  · simp [gradedFrameMatrixDot, Basis.toMatrix_apply, Matrix.updateCol_ne hd,
      Function.update_of_ne hd]

theorem graded_frame_word_coord_abs_dot (b : Basis J ℝ L) (v : I → L) (pick : J → I)
    (hm : gradedIsMaxFrameDot b v pick) (hn : (gradedFrameMatrixDot b v pick).det ≠ 0)
    (j : I) (i : J) : |gradedFrameCoordDot b v pick (v j) i| ≤ 1 := by
  let F := gradedFrameMatrixDot b v pick
  have h := F.det_smul_inv_mulVec_eq_cramer (gradedBasisCoordDot b (v j))
    (isUnit_iff_ne_zero.mpr hn)
  have h' := congrFun h i
  rw [Pi.smul_apply, Matrix.cramer_apply, graded_frame_update_dot] at h'
  change F.det * gradedFrameCoordDot b v pick (v j) i =
    (gradedFrameMatrixDot b v (Function.update pick i j)).det at h'
  have ha := congrArg abs h'
  rw [abs_mul] at ha
  have hF : 0 < |F.det| := abs_pos.mpr hn
  apply le_of_mul_le_mul_left _ hF
  rw [mul_one, ha]
  exact hm _

def gradedUniformFrameBoundDot [Fintype I] (b : Basis J ℝ L)
    (v : I → L) (d : I → ℕ × ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ η : ℝ, δ ∈ Set.Ioc (0 : ℝ) 1 → η ∈ Set.Ioc (0 : ℝ) 1 →
    ∃ pick : J → I,
      let w := gradedScaledWordDot v d δ η
      gradedIsMaxFrameDot b w pick ∧ (gradedFrameMatrixDot b w pick).det ≠ 0 ∧
      (∀ k l, |gradedFrameCoordDot b w pick (w k) l| ≤ 1) ∧
      (∀ i j l, |gradedFrameCoordDot b w pick (⁅w (pick i), w (pick j)⁆) l| ≤ C)

/-- A single constant works for all independent positive scales at most
one and all brackets of the chosen maximum determinant frame. -/
theorem graded_uniform_adapted_frame_dot [Fintype I] [FiniteDimensional ℝ L]
    (b : Basis J ℝ L) (v : I → L) (d : I → ℕ × ℕ) (c : I → I → I → ℝ)
    (hv : Submodule.span ℝ (Set.range v) = ⊤) (htab : gradedBracketTableDot v d c) :
    gradedUniformFrameBoundDot b v d := by
  classical
  obtain ⟨K, hK, hcoeff⟩ := graded_uniform_scaled_coeff_dot d c
  let C : ℝ := ∑ _ : I, K
  refine ⟨C, Finset.sum_nonneg (fun _ _ => hK), ?_⟩
  intro δ η hδ hη
  let w := gradedScaledWordDot v d δ η
  have hw : Submodule.span ℝ (Set.range w) = ⊤ :=
    (graded_scaled_span_eq_dot v d δ η hδ.1 hη.1).trans hv
  obtain ⟨pick, hm, hn⟩ := graded_exists_max_frame_dot b w hw
  have hbound : ∀ k l, |gradedFrameCoordDot b w pick (w k) l| ≤ 1 :=
    graded_frame_word_coord_abs_dot b w pick hm hn
  refine ⟨pick, hm, hn, hbound, ?_⟩
  intro i j l
  have hbr : ⁅w (pick i), w (pick j)⁆ =
      ∑ k : I, gradedScaledCoeffDot d c δ η (pick i) (pick j) k • w k :=
    graded_scaled_bracket_table_dot v d c htab δ η (pick i) (pick j)
  change |gradedFrameCoordDot b w pick (⁅w (pick i), w (pick j)⁆) l| ≤ C
  rw [hbr, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  apply (mul_le_mul_of_nonneg_left (hbound k l) (abs_nonneg _)).trans
  simpa only [mul_one] using hcoeff δ η ⟨hδ.1.le, hδ.2⟩ ⟨hη.1.le, hη.2⟩ (pick i) (pick j) k

/-- Fixed-curve word families: the finite set and bracket table are
selected once, before either scale; no split-filtration assumption. -/
theorem finite_pure_words_uniform_adapted_frames_dot [FiniteDimensional ℝ L]
    (b : Basis J ℝ L) (v : I → L) (d : I → ℕ × ℕ)
    (hv : Submodule.span ℝ (Set.range v) = ⊤)
    (hword : ∀ i j : I, ∃ k : I, v k = ⁅v i, v j⁆ ∧ bracketDegreeGuardDot d i j k) :
    ∃ S : Finset I, ∃ c : S → S → S → ℝ,
      gradedBracketTableDot (fun i : S => v i) (fun i : S => d i) c ∧
      gradedUniformFrameBoundDot b (fun i : S => v i) (fun i : S => d i) := by
  obtain ⟨S, hS, c, hc⟩ := finite_graded_bracket_table_dot v d hword
  exact ⟨S, c, hc, graded_uniform_adapted_frame_dot b (fun i : S => v i)
    (fun i : S => d i) c (hS.trans hv) hc⟩

end WignerPaperISteinStreet

#print axioms WignerPaperISteinStreet.graded_frame_exists_of_span_top_dot
#print axioms WignerPaperISteinStreet.graded_exists_max_frame_dot
#print axioms WignerPaperISteinStreet.graded_frame_coord_apply_dot
#print axioms WignerPaperISteinStreet.graded_frame_coord_reconstruct_dot
#print axioms WignerPaperISteinStreet.graded_frame_update_dot
#print axioms WignerPaperISteinStreet.graded_frame_word_coord_abs_dot
#print axioms WignerPaperISteinStreet.graded_uniform_adapted_frame_dot
#print axioms WignerPaperISteinStreet.finite_pure_words_uniform_adapted_frames_dot
