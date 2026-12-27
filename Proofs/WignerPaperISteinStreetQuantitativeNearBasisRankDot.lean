module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.Linarith

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot

/-- Exact quantitative row bound in finite sup norms. This is
independent of any chosen determinant minor or Lie group. -/
theorem real_matrix_row_norm_bound_dot {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℝ) {e : ℝ} (he : 0 ≤ e) (hM : ∀ i j, |M i j| ≤ e)
    (x : I → ℝ) :
    ‖x ᵥ* M‖ ≤ (Fintype.card I : ℝ) * e * ‖x‖ := by
  classical
  have hnonneg : 0 ≤ (Fintype.card I : ℝ) * e * ‖x‖ :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) he) (norm_nonneg _)
  apply (pi_norm_le_iff_of_nonneg hnonneg).mpr
  intro j
  rw [Real.norm_eq_abs]
  change |∑ i : I, x i * M i j| ≤ _
  calc
    _ ≤ ∑ i : I, |x i * M i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : I, ‖x‖ * e := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      have hx : |x i| ≤ ‖x‖ := by
        simpa only [Real.norm_eq_abs] using (norm_le_pi_norm x i)
      exact mul_le_mul hx (hM i j) (abs_nonneg _) (norm_nonneg x)
    _ = _ := by
      simp [Finset.sum_const,nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc]

/-- A finite matrix with columns uniformly close to the coordinate
basis has an explicitly bounded-below row action. -/
theorem real_matrix_near_identity_row_lower_dot {I : Type*}
    [Fintype I] [DecidableEq I] (Z : Matrix I I ℝ) {e : ℝ} (he : 0 ≤ e)
    (hZ : ∀ i j, |((1 : Matrix I I ℝ) - Z) i j| ≤ e) (x : I → ℝ) :
    (1 - (Fintype.card I : ℝ) * e) * ‖x‖ ≤ ‖x ᵥ* Z‖ := by
  have hE := real_matrix_row_norm_bound_dot ((1 : Matrix I I ℝ) - Z) he hZ x
  have hAdd : (x ᵥ* Z) + (x ᵥ* ((1 : Matrix I I ℝ) - Z)) = x := by
    rw [Matrix.vecMul_sub,Matrix.vecMul_one,add_comm,sub_add_cancel]
  have hTriangle := norm_add_le (x ᵥ* Z) (x ᵥ* ((1 : Matrix I I ℝ) - Z))
  rw [hAdd] at hTriangle
  linarith only [hE,hTriangle]

/-- A bounded coefficient factorization through an approximate basis
gives the true rectangular row lower bound, with no selected inverse
minor or compact-limit Lie group in the statement. -/
theorem real_matrix_composed_rank_lower_dot {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] (M : Matrix I J ℝ)
    (C : Matrix J I ℝ) {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hC : ∀ j i, |C j i| ≤ B)
    (hZ : ∀ i j, |((1 : Matrix I I ℝ) - M*C) i j| ≤ e)
    (x : I → ℝ) :
    (1 - (Fintype.card I : ℝ) * e) * ‖x‖ ≤
      (Fintype.card J : ℝ) * B * ‖x ᵥ* M‖ := by
  have hNear := real_matrix_near_identity_row_lower_dot (M*C) he hZ x
  have hFactor := real_matrix_row_norm_bound_dot C hB hC (x ᵥ* M)
  rw [Matrix.vecMul_vecMul] at hFactor
  exact hNear.trans hFactor

theorem real_matrix_composed_rank_injective_dot {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] (M : Matrix I J ℝ)
    (C : Matrix J I ℝ) {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hSmall : (Fintype.card I : ℝ) * e < 1)
    (hC : ∀ j i, |C j i| ≤ B)
    (hZ : ∀ i j, |((1 : Matrix I I ℝ) - M*C) i j| ≤ e) :
    Function.Injective M.vecMul := by
  intro x y hxy
  change x ᵥ* M = y ᵥ* M at hxy
  by_contra hne
  have h := real_matrix_composed_rank_lower_dot M C he hB hC hZ (x-y)
  rw [Matrix.sub_vecMul,hxy,sub_self,norm_zero,mul_zero] at h
  exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hSmall)
    (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))

/-- A near-basis factorization certifies the actual rectangular Gram
determinant, including the generated dimension zero case. -/
theorem real_matrix_composed_rank_gram_pos_dot {I J : Type*}
    [Fintype I] [Fintype J] [DecidableEq I] (M : Matrix I J ℝ)
    (C : Matrix J I ℝ) {e B : ℝ} (he : 0 ≤ e) (hB : 0 ≤ B)
    (hSmall : (Fintype.card I : ℝ) * e < 1)
    (hC : ∀ j i, |C j i| ≤ B)
    (hZ : ∀ i j, |((1 : Matrix I I ℝ) - M*C) i j| ≤ e) :
    0 < (M*Mᴴ).det :=
  (Matrix.PosDef.mul_conjTranspose_self M
    (real_matrix_composed_rank_injective_dot M C he hB hSmall hC hZ)).det_pos

theorem near_coordinate_basis_entry_bound_dot {d : ℕ}
    (v : Fin d → Fin d → ℝ) {e : ℝ} (he : 0 ≤ e)
    (hClose : ∀ j, ‖v j - (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e) :
    ∀ i j, |((1 : Matrix (Fin d) (Fin d) ℝ) - Matrix.of (fun i j => v j i)) i j| ≤ e := by
  intro i j
  have hx : |v j i - (Pi.single j (1:ℝ) : Fin d → ℝ) i| ≤ e := by
    have h := ((pi_norm_le_iff_of_nonneg he).mp (hClose j)) i
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using h
  have hb : (1 : Matrix (Fin d) (Fin d) ℝ) i j =
      (Pi.single j (1:ℝ) : Fin d → ℝ) i := by
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  change |(1 : Matrix (Fin d) (Fin d) ℝ) i j - v j i| ≤ e
  rw [hb,abs_sub_comm]
  exact hx

/-- A submodule containing one sufficiently close vector to each
standard coordinate vector is the full generated coordinate space.
Only these actual approximate vectors enter the proof. -/
theorem near_coordinate_basis_submodule_eq_top_dot {d : ℕ}
    (H : Submodule ℝ (Fin d → ℝ)) (v : Fin d → Fin d → ℝ)
    (hv : ∀ j, v j ∈ H) {e : ℝ} (he : 0 ≤ e)
    (hSmall : (d:ℝ)*e < 1)
    (hClose : ∀ j, ‖v j - (Pi.single j (1:ℝ) : Fin d → ℝ)‖ ≤ e) :
    H = ⊤ := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => v j i)
  have hZ := near_coordinate_basis_entry_bound_dot v he hClose
  have hSmall' : (Fintype.card (Fin d) : ℝ)*e < 1 := by simpa using hSmall
  have hNear : ∀ x : Fin d → ℝ,
      (1-(Fintype.card (Fin d):ℝ)*e)*‖x‖ ≤ ‖x ᵥ* M‖ :=
    real_matrix_near_identity_row_lower_dot M he hZ
  have hInjective : Function.Injective M.vecMul := by
    intro x y hxy
    change x ᵥ* M = y ᵥ* M at hxy
    by_contra hne
    have h := hNear (x-y)
    rw [Matrix.sub_vecMul,hxy,sub_self,norm_zero] at h
    exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hSmall')
      (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have hUnit : IsUnit M := Matrix.vecMul_injective_iff_isUnit.mp hInjective
  have hSurj : Function.Surjective M.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr hUnit
  apply eq_top_iff.mpr
  intro x _
  obtain ⟨y,hy⟩ := hSurj x
  have hEq : M.mulVec y = ∑ j : Fin d, y j • v j := by
    ext i
    simp [M,Matrix.mulVec,dotProduct,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  rw [←hy,hEq]
  exact H.sum_mem (fun j _ => H.smul_mem _ (hv j))

#print axioms real_matrix_row_norm_bound_dot
#print axioms real_matrix_near_identity_row_lower_dot
#print axioms real_matrix_composed_rank_lower_dot
#print axioms real_matrix_composed_rank_injective_dot
#print axioms real_matrix_composed_rank_gram_pos_dot
#print axioms near_coordinate_basis_entry_bound_dot
#print axioms near_coordinate_basis_submodule_eq_top_dot

end Wigner.SupplementPV.AnalyticWordControlDot
