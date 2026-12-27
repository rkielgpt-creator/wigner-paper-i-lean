module
public import Williamson
public import WignerSupplementWilliamsonUniformDot
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section

/-! Actual uniform Williamson bounds from the author's existing
Q-metric frame construction, using the same matrix Q and frameMat.
The author's rate r has symplectic frequency r⁻¹. This wrapper does not
substitute a new choice of frame or a different Euclidean norm. -/

open Matrix
open scoped Matrix InnerProductSpace BigOperators

noncomputable section
namespace Flandrin
open Wigner.SupplementPV

def supplementEuclideanMatrixDot {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) : EuclideanSpace ℝ n→L[ℝ]EuclideanSpace ℝ n :=
  Q.toEuclideanLin.toContinuousLinearMap

theorem supplementEuclideanMatrix_apply_dot {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    supplementEuclideanMatrixDot Q x = WithLp.toLp 2 (Q *ᵥ WithLp.ofLp x) := rfl

theorem supplementEuclideanMatrix_inner_dot {n : Type*} [Fintype n] [DecidableEq n]
    (Q : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪supplementEuclideanMatrixDot Q x,x⟫_ℝ = qdot Q (WithLp.ofLp x) (WithLp.ofLp x) := by
  rw [supplementEuclideanMatrix_apply_dot,PiLp.inner_apply]
  unfold qdot dotProduct
  apply Finset.sum_congr rfl
  intro i hi
  rfl

theorem supplementQdot_one_norm_dot {n : Type*} [Fintype n] [DecidableEq n]
    (x : EuclideanSpace ℝ n) :
    qdot (1:Matrix n n ℝ) (WithLp.ofLp x) (WithLp.ofLp x) = ‖x‖^2 := by
  rw [← supplementEuclideanMatrix_inner_dot,← real_inner_self_eq_norm_sq]
  rw [supplementEuclideanMatrix_apply_dot,Matrix.one_mulVec,WithLp.toLp_ofLp]

/-- The canonical real J of the author's construction preserves the
literal Euclidean norm, proved from JᵀJ=I. -/
def supplementCanonicalJIsometryDot (d : ℕ) : EuclideanSpace ℝ (JIx d) →ₗᵢ[ℝ]
    EuclideanSpace ℝ (JIx d) where
  toLinearMap := (Matrix.J (Fin d) ℝ).toEuclideanLin
  norm_map' x := by
    let J := Matrix.J (Fin d) ℝ
    have hJ : Jᵀ*(1:Matrix (JIx d) (JIx d) ℝ)*J=1 := by
      dsimp [J]
      rw [Matrix.J_transpose,Matrix.mul_one,Matrix.neg_mul,Matrix.J_squared,neg_neg]
    have hsq : ‖J.toEuclideanLin x‖^2 = ‖x‖^2 := by
      have h := qdot_pullback J (1:Matrix (JIx d) (JIx d) ℝ) (WithLp.ofLp x) (WithLp.ofLp x)
      rw [hJ,supplementQdot_one_norm_dot] at h
      have h' := supplementQdot_one_norm_dot (J.toEuclideanLin x)
      simp only [Matrix.ofLp_toLpLin] at h'
      exact h'.symm.trans h.symm
    change ‖J.toEuclideanLin x‖=‖x‖
    nlinarith only [norm_nonneg (J.toEuclideanLin x),norm_nonneg x,hsq]

/-- Extract the true frequencies of the original Q-metric frame
from the actual matrix quadratic form sandwich. -/
theorem supplement_author_Williamson_frequency_dot
    {d : ℕ} (Q : Matrix (JIx d) (JIx d) ℝ) (hQ : Q.PosDef)
    (f : MetricFrame Q) (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hquad : ∀ x : EuclideanSpace ℝ (JIx d),
      c*‖x‖^2 ≤ qdot Q (WithLp.ofLp x) (WithLp.ofLp x) ∧
        qdot Q (WithLp.ofLp x) (WithLp.ofLp x) ≤ C*‖x‖^2) :
    ∀ i, c ≤ (f.r i)⁻¹ ∧ (f.r i)⁻¹ ≤ C := by
  let Qop := supplementEuclideanMatrixDot Q
  have hsym : Qop.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ.isHermitian
  have hbounds := symmetric_quadratic_norm_sandwich_dot Qop hsym c C hc hcC
    (fun x => by simpa only [Qop,supplementEuclideanMatrix_inner_dot] using hquad x)
  intro i
  let q : EuclideanSpace ℝ (JIx d) := WithLp.toLp 2 (f.q i)
  let p : EuclideanSpace ℝ (JIx d) := WithLp.toLp 2 (f.p i)
  have hq : q ≠ 0 := by
    intro he
    have he' := congrArg (fun x : EuclideanSpace ℝ (JIx d) => WithLp.ofLp x) he
    have hz : f.q i=0 := by simpa [q] using he'
    have h := f.qq i i
    rw [hz] at h
    simp [qdot] at h
  have hham (x : JIx d→ℝ) :
      Q *ᵥ (metricHam Q *ᵥ x) = Matrix.J (Fin d) ℝ *ᵥ x := by
    rw [metricHam,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv_cancel_left _ _
      (isUnit_iff_ne_zero.mpr hQ.det_pos.ne')]
  have hqeq : supplementCanonicalJIsometryDot d q = f.r i • Qop p := by
    change WithLp.toLp 2 (Matrix.J (Fin d) ℝ *ᵥ f.q i) =
      f.r i • WithLp.toLp 2 (Q *ᵥ f.p i)
    rw [← hham (f.q i),f.Aq,Matrix.mulVec_smul]
    rfl
  have hpeq : supplementCanonicalJIsometryDot d p = (-f.r i) • Qop q := by
    change WithLp.toLp 2 (Matrix.J (Fin d) ℝ *ᵥ f.p i) =
      (-f.r i) • WithLp.toLp 2 (Q *ᵥ f.q i)
    rw [← hham (f.p i),f.Ap,Matrix.mulVec_smul]
    rfl
  exact williamson_paired_frequency_bounds_dot Qop (supplementCanonicalJIsometryDot d)
    q p (f.r i) c C (f.pos i) hq hbounds hqeq hpeq

/-- The same frequency bounds yield the exact c,C sandwich for the
actual frameDiag of the author; two copies of each frequency retained. -/
theorem supplement_author_frameDiag_bounds_dot {d : ℕ} (r : Fin d→ℝ)
    (c C : ℝ) (hr : ∀ i,c ≤ (r i)⁻¹ ∧ (r i)⁻¹ ≤ C)
    (x : EuclideanSpace ℝ (JIx d)) :
    c*‖x‖^2 ≤ qdot (frameDiag r) (WithLp.ofLp x) (WithLp.ofLp x) ∧
      qdot (frameDiag r) (WithLp.ofLp x) (WithLp.ofLp x) ≤ C*‖x‖^2 := by
  rw [diag_energy]
  have hnorm : ‖x‖^2 = ∑ i:Fin d, ((WithLp.ofLp x (Sum.inl i))^2+(WithLp.ofLp x (Sum.inr i))^2) := by
    rw [PiLp.norm_sq_eq_of_L2,Fintype.sum_sum_type,← Finset.sum_add_distrib]
    simp [Real.norm_eq_abs,sq_abs]
  rw [hnorm]
  constructor
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hr i).1 (by positivity)
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (hr i).2 (by positivity)

/-- The author's own frame and inverse have uniform Euclidean operator
norm ≤√(C/c). This is the precise bounded Williamson change needed
for the uniform common-domain estimates in (5.2). -/
theorem supplement_author_Williamson_frame_norm_dot
    {d : ℕ} (Q : Matrix (JIx d) (JIx d) ℝ) (hQ : Q.PosDef)
    (f : MetricFrame Q) (c C : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hquad : ∀ x : EuclideanSpace ℝ (JIx d),
      c*‖x‖^2 ≤ qdot Q (WithLp.ofLp x) (WithLp.ofLp x) ∧
        qdot Q (WithLp.ofLp x) (WithLp.ofLp x) ≤ C*‖x‖^2) :
    ‖supplementEuclideanMatrixDot (frameMat f)‖ ≤ √(C/c) ∧
      ‖supplementEuclideanMatrixDot (frameMat f)⁻¹‖ ≤ √(C/c) := by
  let S := frameMat f
  let M := supplementEuclideanMatrixDot S
  let N := supplementEuclideanMatrixDot S⁻¹
  have hr := supplement_author_Williamson_frequency_dot Q hQ f c C hc hcC hquad
  have hcong (x : EuclideanSpace ℝ (JIx d)) :
      qdot Q (WithLp.ofLp (M x)) (WithLp.ofLp (M x)) =
      qdot (frameDiag f.r) (WithLp.ofLp x) (WithLp.ofLp x) := by
    rw [show WithLp.ofLp (M x)=S *ᵥ WithLp.ofLp x by rfl,
      ← qdot_pullback,frame_diagonal f hQ]
  have hM (x : EuclideanSpace ℝ (JIx d)) :
      c*‖M x‖^2 ≤ C*‖x‖^2 ∧ c*‖x‖^2 ≤ C*‖M x‖^2 := by
    have hf := supplement_author_frameDiag_bounds_dot f.r c C hr x
    have h := hquad (M x)
    rw [hcong x] at h
    exact ⟨h.1.trans hf.2,hf.1.trans h.2⟩
  have hSinv : IsUnit S.det := SymplecticGroup.symplectic_det (frame_symplectic f hQ)
  have hMN (x : EuclideanSpace ℝ (JIx d)) : M (N x)=x := by
    change WithLp.toLp 2 (S *ᵥ (S⁻¹ *ᵥ WithLp.ofLp x)) = x
    rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv S hSinv,Matrix.one_mulVec,WithLp.toLp_ofLp]
  have hratio : 0 ≤ C/c := div_nonneg (hc.le.trans hcC) hc.le
  have hsqrt {x y : ℝ} (_hx : 0 ≤ x) (hy : 0 ≤ y) (h : c*x^2 ≤ C*y^2) :
      x ≤ √(C/c)*y := by
    have hd : x^2 ≤ (C/c)*y^2 := by
      have h' : x^2 ≤ (C*y^2)/c := (le_div_iff₀ hc).mpr (by nlinarith only [h])
      convert h' using 1
      ring
    have hh := Real.le_sqrt_of_sq_le hd
    rw [Real.sqrt_mul hratio,Real.sqrt_sq hy] at hh
    exact hh
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    exact hsqrt (norm_nonneg _) (norm_nonneg _) (hM x).1
  · apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
    intro x
    have hx := (hM (N x)).2
    rw [hMN x] at hx
    exact hsqrt (norm_nonneg _) (norm_nonneg _) hx

#print axioms supplementEuclideanMatrix_inner_dot
#print axioms supplementQdot_one_norm_dot
#print axioms supplement_author_Williamson_frequency_dot
#print axioms supplement_author_frameDiag_bounds_dot
#print axioms supplement_author_Williamson_frame_norm_dot

end Flandrin
end

