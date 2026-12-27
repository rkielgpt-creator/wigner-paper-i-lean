module

public import WignerSupplementGeneralStreetReserveMotionDot
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Pi

@[expose] public section
noncomputable section
open Set Matrix
open scoped Matrix BigOperators

namespace Wigner.SupplementPV

abbrev ReserveScalarIndexDot (n : ℕ) := Fin n × Fin 4 × Bool

/-- Fixed linear scalar-coordinate identification of the actual
entire reserve parameter space. It depends only on the positive
block count, never on a selected frame, axis-scale order or flip. -/
def reserveScalarCoordinatesDot (n : ℕ) :
    (Fin n→GeneralStreetBlockParamDot) ≃ₗ[ℝ] (ReserveScalarIndexDot n→ℝ) where
  toFun x k := if k.2.2 then (x k.1 k.2.1).1 else (x k.1 k.2.1).2
  invFun a k l := (a (k,l,true),a (k,l,false))
  left_inv := by
    intro x
    funext k l
    exact Prod.ext rfl rfl
  right_inv := by
    intro a
    funext k
    rcases k with ⟨i,j,axis⟩
    cases axis <;> rfl
  map_add' := by
    intro x y
    funext k
    rcases k with ⟨i,j,axis⟩
    cases axis <;> rfl
  map_smul' := by
    intro c x
    funext k
    rcases k with ⟨i,j,axis⟩
    cases axis <;> rfl

def canonicalReserveDirectionDot (n : ℕ) (k : ReserveScalarIndexDot n) :
    Fin n→GeneralStreetBlockParamDot :=
  (reserveScalarCoordinatesDot n).symm (Pi.single k (1:ℝ) : ReserveScalarIndexDot n→ℝ)

theorem reserve_scalar_coordinate_abs_dot {n : ℕ} (x : Fin n→GeneralStreetBlockParamDot)
    (k : ReserveScalarIndexDot n) : |reserveScalarCoordinatesDot n x k|≤‖x‖ := by
  have h₁ : ‖x k.1 k.2.1‖≤‖x k.1‖ := norm_le_pi_norm (x k.1) k.2.1
  have h₂ : ‖x k.1‖≤‖x‖ := norm_le_pi_norm x k.1
  rcases k with ⟨a,b,axis⟩
  cases axis
  · change |(x a b).2|≤‖x‖
    rw [←Real.norm_eq_abs]
    exact (norm_snd_le (x a b)).trans (h₁.trans h₂)
  · change |(x a b).1|≤‖x‖
    rw [←Real.norm_eq_abs]
    exact (norm_fst_le (x a b)).trans (h₁.trans h₂)

theorem reserve_norm_le_of_scalar_coordinates_dot {n : ℕ} (x : Fin n→GeneralStreetBlockParamDot)
    {B : ℝ} (hB : 0≤B) (h : ∀ k, |reserveScalarCoordinatesDot n x k|≤B) : ‖x‖≤B := by
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro a
  apply (pi_norm_le_iff_of_nonneg hB).mpr
  intro b
  rw [Prod.norm_def,max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs]
  exact ⟨h (a,b,true),
    h (a,b,false)⟩

theorem canonical_reserve_direction_norm_dot (n : ℕ) (k : ReserveScalarIndexDot n) :
    ‖canonicalReserveDirectionDot n k‖≤1 := by
  apply reserve_norm_le_of_scalar_coordinates_dot _ zero_le_one
  intro j
  rw [canonicalReserveDirectionDot,LinearEquiv.apply_symm_apply]
  by_cases hj : j=k
  · subst j
    simp
  · simp [hj]

theorem canonical_reserve_directions_reconstruct_dot {n : ℕ}
    (x : Fin n→GeneralStreetBlockParamDot) :
    (∑ k : ReserveScalarIndexDot n, reserveScalarCoordinatesDot n x k •
      canonicalReserveDirectionDot n k)=x := by
  classical
  apply (reserveScalarCoordinatesDot n).injective
  rw [map_sum]
  simp only [map_smul,canonicalReserveDirectionDot,LinearEquiv.apply_symm_apply]
  have heq : (∑ k : ReserveScalarIndexDot n, reserveScalarCoordinatesDot n x k •
      (Pi.single k (1:ℝ) : ReserveScalarIndexDot n→ℝ)) =
        ∑ k : ReserveScalarIndexDot n, Pi.single k (reserveScalarCoordinatesDot n x k) := by
    apply Finset.sum_congr rfl
    intro k _
    funext j
    by_cases hj : j=k
    · subst j
      simp
    · simp [Pi.smul_apply,hj]
  rw [heq,Finset.univ_sum_single]

/-- The true sampled directional Jacobian factors through the full
Jacobian in ALL fixed canonical directions. Coefficients of this
factorization are bounded by one from the actual direction norms. -/
theorem canonical_reserve_matrix_factorization_dot {n m : ℕ} {J : Type*}
    (T : (Fin n→GeneralStreetBlockParamDot)→L[ℝ] (Fin m→ℝ))
    (D : J→Fin n→GeneralStreetBlockParamDot) (hD : ∀ j, ‖D j‖≤1) :
    let M : Matrix (Fin m) (ReserveScalarIndexDot n) ℝ :=
      Matrix.of (fun a k => T (canonicalReserveDirectionDot n k) a)
    let C : Matrix (ReserveScalarIndexDot n) J ℝ :=
      Matrix.of (fun k j => reserveScalarCoordinatesDot n (D j) k)
    let S : Matrix (Fin m) J ℝ := Matrix.of (fun a j => T (D j) a)
    S=M*C ∧ ∀ k j, |C k j|≤1 := by
  dsimp only
  constructor
  · ext a j
    change T (D j) a = ∑ k : ReserveScalarIndexDot n,
      T (canonicalReserveDirectionDot n k) a * reserveScalarCoordinatesDot n (D j) k
    calc
      _ = T (∑ k : ReserveScalarIndexDot n, reserveScalarCoordinatesDot n (D j) k •
          canonicalReserveDirectionDot n k) a := by rw [canonical_reserve_directions_reconstruct_dot]
      _ = _ := by
        simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
  · intro k j
    exact (reserve_scalar_coordinate_abs_dot (D j) k).trans (hD j)

/-- Positive Gram of a real factorization implies row injectivity and
positive Gram of the original rectangular matrix. This avoids
selecting a different pivot minor at every parameter. -/
theorem real_matrix_gram_pos_of_factor_gram_pos_dot {I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (M : Matrix I J ℝ) (C : Matrix J K ℝ)
    (h : 0<((M*C)*(M*C)ᴴ).det) : 0<(M*Mᴴ).det := by
  have hUnit : IsUnit ((M*C)*(M*C)ᴴ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (ne_of_gt h))
  have hF : Function.Injective (M*C).vecMul := by
    intro x y hxy
    have hy : x ᵥ* ((M*C)*(M*C)ᴴ) = y ᵥ* ((M*C)*(M*C)ᴴ) := by
      simp only [←Matrix.vecMul_vecMul,hxy]
    exact Matrix.vecMul_injective_iff_isUnit.mpr hUnit hy
  have hM : Function.Injective M.vecMul := by
    intro x y hxy
    apply hF
    simp only [←Matrix.vecMul_vecMul,hxy]
  exact (Matrix.PosDef.mul_conjTranspose_self M hM).det_pos

/-- Uniform quantitative rank for the fixed all-slot matrix. The
compactness here is only of bounded finite entry arrays (the true
Jacobian bound and true bounded factor coefficients). No normalized
limit group or varying direction family is introduced. -/
theorem bounded_matrix_factor_gram_uniform_dot {P I J K : Type*}
    [Fintype I] [Fintype J] [Fintype K] [DecidableEq I]
    (M : P→Matrix I J ℝ) (C : P→Matrix J K ℝ)
    {B D c : ℝ} (hB : 0≤B) (hD : 0≤D) (hc : 0<c)
    (hM : ∀ p i j, |M p i j|≤B) (hC : ∀ p j k, |C p j k|≤D)
    (hRank : ∀ p, c≤((M p*C p)*(M p*C p)ᴴ).det) :
    ∃ c' : ℝ, 0<c' ∧ ∀ p, c'≤(M p*(M p)ᴴ).det := by
  classical
  let E := (I→J→ℝ)×(J→K→ℝ)
  let a (p : P) : E := (M p,C p)
  let F (x : E) : ℝ := ((Matrix.of x.1*Matrix.of x.2)*(Matrix.of x.1*Matrix.of x.2)ᴴ).det
  let H (x : E) : ℝ := (Matrix.of x.1*(Matrix.of x.1)ᴴ).det
  have hA : Continuous (fun x : E => Matrix.of x.1) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
  have hY : Continuous (fun x : E => Matrix.of x.2) := by
    apply continuous_matrix
    intro j k
    exact (continuous_apply k).comp ((continuous_apply j).comp continuous_snd)
  have hF : Continuous F :=
    ((hA.matrix_mul hY).matrix_mul (hA.matrix_mul hY).matrix_conjTranspose).matrix_det
  have hH : Continuous H := (hA.matrix_mul hA.matrix_conjTranspose).matrix_det
  let L : Set E := Metric.closedBall 0 (max B D) ∩ {x | c≤F x}
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right (isClosed_le continuous_const hF)
  have ha (p : P) : a p∈L := by
    refine ⟨?_,hRank p⟩
    rw [Metric.mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff]
    constructor
    · apply (pi_norm_le_iff_of_nonneg (hB.trans (le_max_left B D))).mpr
      intro i
      apply (pi_norm_le_iff_of_nonneg (hB.trans (le_max_left B D))).mpr
      intro j
      simpa only [Real.norm_eq_abs] using ((hM p i j).trans (le_max_left B D))
    · apply (pi_norm_le_iff_of_nonneg (hD.trans (le_max_right B D))).mpr
      intro j
      apply (pi_norm_le_iff_of_nonneg (hD.trans (le_max_right B D))).mpr
      intro k
      simpa only [Real.norm_eq_abs] using ((hC p j k).trans (le_max_right B D))
  have hPos : ∀ x∈L, 0<H x := by
    intro x hx
    exact real_matrix_gram_pos_of_factor_gram_pos_dot (Matrix.of x.1) (Matrix.of x.2)
      (hc.trans_le hx.2)
  obtain ⟨c',hc',hLower⟩ := hL.exists_forall_le' hH.continuousOn hPos
  exact ⟨c',hc',fun p => hLower (a p) (ha p)⟩

/-- Replace the actual sampled direction family, which may vary with
the finite coarse-axis/flip cases, by ALL fixed scalar reserve axes.
The only uniform full-Jacobian input is its true entry bound, supplied
by actual normalized signed-word jets. -/
theorem canonical_all_reserve_gram_uniform_dot {P J : Type*} {n m : ℕ} [Fintype J]
    (T : P→(Fin n→GeneralStreetBlockParamDot)→L[ℝ] (Fin m→ℝ))
    (D : P→J→Fin n→GeneralStreetBlockParamDot) (hD : ∀ p j, ‖D p j‖≤1)
    {B c : ℝ} (hB : 0≤B) (hc : 0<c)
    (hBound : ∀ p a k, |T p (canonicalReserveDirectionDot n k) a|≤B)
    (hRank : ∀ p, c≤((Matrix.of (fun a j => T p (D p j) a) : Matrix (Fin m) J ℝ) *
      (Matrix.of (fun a j => T p (D p j) a) : Matrix (Fin m) J ℝ)ᴴ).det) :
    ∃ c' : ℝ, 0<c' ∧ ∀ p,
      c'≤((Matrix.of (fun a k => T p (canonicalReserveDirectionDot n k) a) :
        Matrix (Fin m) (ReserveScalarIndexDot n) ℝ) *
        (Matrix.of (fun a k => T p (canonicalReserveDirectionDot n k) a) :
          Matrix (Fin m) (ReserveScalarIndexDot n) ℝ)ᴴ).det := by
  let M (p : P) : Matrix (Fin m) (ReserveScalarIndexDot n) ℝ :=
    Matrix.of (fun a k => T p (canonicalReserveDirectionDot n k) a)
  let C (p : P) : Matrix (ReserveScalarIndexDot n) J ℝ :=
    Matrix.of (fun k j => reserveScalarCoordinatesDot n (D p j) k)
  have hFact (p : P) : (Matrix.of (fun a j => T p (D p j) a) : Matrix (Fin m) J ℝ)=M p*C p ∧
      ∀ k j, |C p k j|≤1 :=
    canonical_reserve_matrix_factorization_dot (T p) (D p) (hD p)
  have hR (p : P) : c≤((M p*C p)*(M p*C p)ᴴ).det := by
    rw [←(hFact p).1]
    exact hRank p
  exact bounded_matrix_factor_gram_uniform_dot M C hB zero_le_one hc hBound (fun p => (hFact p).2) hR

#print axioms reserve_scalar_coordinate_abs_dot
#print axioms reserve_norm_le_of_scalar_coordinates_dot
#print axioms canonical_reserve_direction_norm_dot
#print axioms canonical_reserve_directions_reconstruct_dot
#print axioms canonical_reserve_matrix_factorization_dot
#print axioms real_matrix_gram_pos_of_factor_gram_pos_dot
#print axioms bounded_matrix_factor_gram_uniform_dot
#print axioms canonical_all_reserve_gram_uniform_dot

end Wigner.SupplementPV
