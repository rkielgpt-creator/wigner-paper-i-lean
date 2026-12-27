module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section
open Matrix
open scoped Matrix BigOperators

namespace Wigner.SupplementPV.AnalyticWordControlDot

/-- Fixed nodes 0,...,N. All sample weights are chosen once, independent of
the actual analytic curve, its scale, and its codomain. -/
def finiteSampleVandermondeDot (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  Matrix.vandermonde (fun i : Fin (N+1) => (i.val : ℝ))

def finiteSampleWeightsDot (N : ℕ) : Matrix (Fin (N+1)) (Fin (N+1)) ℝ :=
  (finiteSampleVandermondeDot N)⁻¹

theorem finite_sample_vandermonde_nonzero_dot (N : ℕ) :
    (finiteSampleVandermondeDot N).det ≠ 0 := by
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  intro i j hij
  apply Fin.ext
  change (i.val : ℝ) = (j.val : ℝ) at hij
  exact_mod_cast hij

theorem finite_sample_weights_orthogonal_dot (N : ℕ) (n k : Fin (N+1)) :
    (∑ i : Fin (N+1), finiteSampleWeightsDot N n i * (i.val : ℝ)^k.val) =
      if n = k then 1 else 0 := by
  have hm := Matrix.nonsing_inv_mul (finiteSampleVandermondeDot N)
    (isUnit_iff_ne_zero.mpr (finite_sample_vandermonde_nonzero_dot N))
  have h := congrArg (fun M : Matrix (Fin (N+1)) (Fin (N+1)) ℝ => M n k) hm
  simpa only [Matrix.mul_apply,finiteSampleVandermondeDot,
    Matrix.vandermonde_apply,finiteSampleWeightsDot,Matrix.one_apply] using h

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

def finiteTaylorPolynomialDot {N : ℕ} (a : Fin (N+1) → F) (t : ℝ) : F :=
  ∑ k : Fin (N+1), t^k.val • a k

/-- Actual finite linear combination of samples of the original function.
The inverse scale is explicit and is not a formal coefficient operation. -/
def finiteSampleCoefficientDot {N : ℕ} (f : ℝ → F) (h : ℝ) (n : Fin (N+1)) : F :=
  (h^n.val)⁻¹ • ∑ i : Fin (N+1), finiteSampleWeightsDot N n i • f (h*(i.val:ℝ))

theorem finite_sample_coefficient_linear_combination_dot {N : ℕ}
    (f : ℝ → F) (h : ℝ) (n : Fin (N+1)) :
    finiteSampleCoefficientDot f h n =
      ∑ i : Fin (N+1), ((h^n.val)⁻¹ * finiteSampleWeightsDot N n i) • f (h*(i.val:ℝ)) := by
  simp only [finiteSampleCoefficientDot,Finset.smul_sum,smul_smul]

/-- Exact reproduction of each coefficient of a vector-valued polynomial
of degree at most N, using the literal inverse Vandermonde matrix. -/
theorem finite_sample_polynomial_weighted_exact_dot {N : ℕ}
    (a : Fin (N+1) → F) (h : ℝ) (n : Fin (N+1)) :
    (∑ i : Fin (N+1), finiteSampleWeightsDot N n i • finiteTaylorPolynomialDot a (h*(i.val:ℝ))) =
      h^n.val • a n := by
  classical
  unfold finiteTaylorPolynomialDot
  simp only [Finset.smul_sum,smul_smul,mul_pow]
  rw [Finset.sum_comm]
  calc
    (∑ k : Fin (N+1), ∑ i : Fin (N+1),
      (finiteSampleWeightsDot N n i * (h^k.val * (i.val:ℝ)^k.val)) • a k) =
        ∑ k : Fin (N+1), (h^k.val *
          (∑ i : Fin (N+1), finiteSampleWeightsDot N n i * (i.val:ℝ)^k.val)) • a k := by
      apply Finset.sum_congr rfl
      intro k _
      rw [←Finset.sum_smul,Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = h^n.val • a n := by
      simp_rw [finite_sample_weights_orthogonal_dot]
      rw [Finset.sum_eq_single n]
      · simp
      · intro k _ hkn
        simp [Ne.symm hkn]
      · simp

theorem finite_sample_polynomial_exact_dot {N : ℕ}
    (a : Fin (N+1) → F) {h : ℝ} (hh : h ≠ 0) (n : Fin (N+1)) :
    finiteSampleCoefficientDot (finiteTaylorPolynomialDot a) h n = a n := by
  rw [finiteSampleCoefficientDot,finite_sample_polynomial_weighted_exact_dot,
    smul_smul,inv_mul_cancel₀ (pow_ne_zero _ hh),one_smul]

/-- One dimension/order-dependent bound on every inverse Vandermonde row,
including the node-size factor in the Taylor remainder estimate. -/
def finiteSampleCoefficientBoundDot (N : ℕ) : ℝ :=
  (∑ n : Fin (N+1), ∑ i : Fin (N+1), |finiteSampleWeightsDot N n i|) *
    ((N+1 : ℕ) : ℝ)^(N+1)

theorem finite_sample_coefficient_bound_nonneg_dot (N : ℕ) :
    0 ≤ finiteSampleCoefficientBoundDot N := by
  unfold finiteSampleCoefficientBoundDot
  exact mul_nonneg (Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun i _ => abs_nonneg _)))
    (pow_nonneg (Nat.cast_nonneg _) _)

/-- Uniform quantitative recovery from true finite Taylor remainder, for
any real normed codomain. The factor h^(-n) loses at most N powers; the
remainder has N+1 powers, leaving the same O(h) bound for all n ≤ N. -/
theorem finite_sample_coefficient_error_dot {N : ℕ}
    (f : ℝ → F) (a : Fin (N+1) → F) {r C h : ℝ}
    (hC : 0 ≤ C) (hh : 0 < h) (hh1 : h ≤ 1)
    (hhr : h*((N+1 : ℕ) : ℝ) ≤ r)
    (hRem : ∀ t : ℝ, |t| ≤ r →
      ‖f t - finiteTaylorPolynomialDot a t‖ ≤ C * |t|^(N+1))
    (n : Fin (N+1)) :
    ‖finiteSampleCoefficientDot f h n - a n‖ ≤
      C * finiteSampleCoefficientBoundDot N * h := by
  have hnN : n.val ≤ N := Nat.lt_succ_iff.mp n.isLt
  let D : ℝ := ((N+1 : ℕ) : ℝ)
  let row : ℝ := ∑ i : Fin (N+1), |finiteSampleWeightsDot N n i|
  have hrow : 0 ≤ row := by
    dsimp [row]
    exact Finset.sum_nonneg (fun i _ => abs_nonneg _)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsample : ∀ i : Fin (N+1),
      ‖f (h*(i.val:ℝ)) - finiteTaylorPolynomialDot a (h*(i.val:ℝ))‖ ≤ C*(h*D)^(N+1) := by
    intro i
    have hi : (i.val:ℝ) ≤ D := by
      dsimp [D]
      exact_mod_cast (Nat.le_of_lt i.isLt)
    have ht0 : 0 ≤ h*(i.val:ℝ) := by positivity
    have htD : h*(i.val:ℝ) ≤ h*D := mul_le_mul_of_nonneg_left hi hh.le
    have ht : |h*(i.val:ℝ)| ≤ r := by
      rw [abs_of_nonneg ht0]
      exact le_trans htD hhr
    apply (hRem _ ht).trans
    rw [abs_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0 htD _) hC
  have hdiff : finiteSampleCoefficientDot f h n - a n =
      (h^n.val)⁻¹ • ∑ i : Fin (N+1), finiteSampleWeightsDot N n i •
        (f (h*(i.val:ℝ)) - finiteTaylorPolynomialDot a (h*(i.val:ℝ))) := by
    rw [←finite_sample_polynomial_exact_dot a hh.ne' n]
    simp only [finiteSampleCoefficientDot,smul_sub,Finset.sum_sub_distrib]
  have hsum :
      ‖∑ i : Fin (N+1), finiteSampleWeightsDot N n i •
        (f (h*(i.val:ℝ)) - finiteTaylorPolynomialDot a (h*(i.val:ℝ)))‖ ≤
        row * (C*(h*D)^(N+1)) := by
    calc
      _ ≤ ∑ i : Fin (N+1), ‖finiteSampleWeightsDot N n i •
        (f (h*(i.val:ℝ)) - finiteTaylorPolynomialDot a (h*(i.val:ℝ)))‖ :=
        norm_sum_le _ _
      _ ≤ ∑ i : Fin (N+1), |finiteSampleWeightsDot N n i| * (C*(h*D)^(N+1)) := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hsample i) (abs_nonneg _)
      _ = _ := by simp [row,Finset.sum_mul]
  have hpSplit : h^(N+1) = h^n.val*h^(N+1-n.val) := by
    rw [←pow_add]
    congr 1
    omega
  have hcancel : (h^n.val)⁻¹ * (row*(C*(h*D)^(N+1))) =
      row*C*D^(N+1)*h^(N+1-n.val) := by
    calc
      _ = (h^n.val)⁻¹*h^n.val*(row*C*D^(N+1)*h^(N+1-n.val)) := by
        rw [mul_pow,hpSplit]
        ring
      _ = _ := by rw [inv_mul_cancel₀ (pow_ne_zero _ hh.ne'),one_mul]
  have hrowle : row ≤ ∑ j : Fin (N+1), ∑ i : Fin (N+1), |finiteSampleWeightsDot N j i| := by
    dsimp [row]
    have hnn (j : Fin (N+1)) : 0 ≤ ∑ i : Fin (N+1), |finiteSampleWeightsDot N j i| :=
      Finset.sum_nonneg (fun i _ => abs_nonneg _)
    exact Finset.single_le_sum (fun j _ => hnn j) (Finset.mem_univ n)
  calc
    ‖finiteSampleCoefficientDot f h n - a n‖ =
        (h^n.val)⁻¹ * ‖∑ i : Fin (N+1), finiteSampleWeightsDot N n i •
          (f (h*(i.val:ℝ)) - finiteTaylorPolynomialDot a (h*(i.val:ℝ)))‖ := by
      rw [hdiff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (pow_pos hh _))]
    _ ≤ (h^n.val)⁻¹ * (row*(C*(h*D)^(N+1))) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = row*C*D^(N+1)*h^(N+1-n.val) := hcancel
    _ ≤ row*C*D^(N+1)*h :=
      mul_le_mul_of_nonneg_left
        (pow_le_of_le_one hh.le hh1 (by omega : N+1-n.val ≠ 0)) (by positivity)
    _ ≤ C * finiteSampleCoefficientBoundDot N * h := by
      unfold finiteSampleCoefficientBoundDot
      dsimp [D] at *
      calc
        _ ≤ (∑ j : Fin (N+1), ∑ i : Fin (N+1), |finiteSampleWeightsDot N j i|) *
            C * ((N+1 : ℕ):ℝ)^(N+1) * h := by
          gcongr
        _ = _ := by ring

/-- A single sampling scale works for every member of a parameter family
and all of its coefficients through N. The actual finite Taylor remainder
bound is explicit; no compact-limit group realization is used. -/
theorem uniform_finite_sample_coefficient_approx_dot {P : Type*} {N : ℕ}
    (f : P → ℝ → F) (a : P → Fin (N+1) → F) (K : Set P)
    {r C ε : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hε : 0 < ε)
    (hRem : ∀ p ∈ K, ∀ t : ℝ, |t| ≤ r →
      ‖f p t - finiteTaylorPolynomialDot (a p) t‖ ≤ C * |t|^(N+1)) :
    ∃ h : ℝ, 0 < h ∧ h ≤ 1 ∧ h*((N+1 : ℕ):ℝ) ≤ r ∧
      ∀ p ∈ K, ∀ n : Fin (N+1), ‖finiteSampleCoefficientDot (f p) h n - a p n‖ ≤ ε := by
  let D : ℝ := ((N+1 : ℕ):ℝ)
  let B : ℝ := C * finiteSampleCoefficientBoundDot N
  have hD : 0 < D := by dsimp [D]; positivity
  have hB : 0 ≤ B := mul_nonneg hC (finite_sample_coefficient_bound_nonneg_dot N)
  have hB1 : 0 < 1+B := by linarith
  let h := min 1 (min (r/D) (ε/(1+B)))
  have hh : 0 < h := lt_min zero_lt_one (lt_min (div_pos hr hD) (div_pos hε hB1))
  have hh1 : h ≤ 1 := min_le_left _ _
  have hhr : h*D ≤ r := (le_div_iff₀ hD).mp
    (le_trans (min_le_right _ _) (min_le_left _ _))
  have hhe : h ≤ ε/(1+B) := le_trans (min_le_right _ _) (min_le_right _ _)
  have hBhe : B*h ≤ ε := by
    have hmul := (le_div_iff₀ hB1).mp hhe
    nlinarith only [hmul,hh.le]
  refine ⟨h,hh,hh1,hhr,?_⟩
  intro p hp n
  exact (finite_sample_coefficient_error_dot (f p) (a p) hC hh hh1 hhr (hRem p hp) n).trans hBhe

#print axioms finite_sample_vandermonde_nonzero_dot
#print axioms finite_sample_weights_orthogonal_dot
#print axioms finite_sample_coefficient_linear_combination_dot
#print axioms finite_sample_polynomial_weighted_exact_dot
#print axioms finite_sample_polynomial_exact_dot
#print axioms finite_sample_coefficient_bound_nonneg_dot
#print axioms finite_sample_coefficient_error_dot
#print axioms uniform_finite_sample_coefficient_approx_dot

end Wigner.SupplementPV.AnalyticWordControlDot
