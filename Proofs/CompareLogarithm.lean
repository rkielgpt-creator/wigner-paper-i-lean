module
public import ShiftCayleyCorner
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-! Matrix logarithm in a neighborhood of the identity, as the
smooth local inverse of the exponential. -/
noncomputable section
namespace Flandrin.Graph
open Filter NormedSpace
open scoped Topology Matrix.Norms.Operator
variable {d : ℕ}

theorem matrix_exp_deriv (d : ℕ) :
    HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ (Mat d) : Mat d →L[ℝ] Mat d) 0 :=
  hasStrictFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Mat d)

def localLog : Mat d → Mat d :=
  (matrix_exp_deriv d).localInverse _ _ _

theorem localLog_one (d : ℕ) : localLog (1 : Mat d) = 0 := by
  have h := (matrix_exp_deriv d).localInverse_apply_image
  rw [exp_zero] at h
  exact h

theorem localLog_exp (d : ℕ) : ∀ᶠ A in 𝓝 (0 : Mat d), localLog (exp A) = A :=
  (matrix_exp_deriv d).eventually_left_inverse

theorem exp_localLog (d : ℕ) : ∀ᶠ A in 𝓝 (1 : Mat d), exp (localLog A) = A := by
  have h := (matrix_exp_deriv d).eventually_right_inverse
  rw [exp_zero] at h
  exact h

theorem localLog_diff (d : ℕ) : ContDiffAt ℝ 3 (@localLog d) 1 := by
  have hs : ContDiffAt ℝ 3 exp (0 : Mat d) :=
    (NormedSpace.exp_analytic (𝕂 := ℝ) _).contDiffAt
  have h := hs.to_localInverse (matrix_exp_deriv d).hasFDerivAt (by norm_num)
  rw [exp_zero] at h
  exact h

theorem localLog_deriv {f : ℝ → Mat d} {a : Mat d} (hf : HasDerivAt f a 0) (hz : f 0 = 1) :
    HasDerivAt (fun t => localLog (f t)) a 0 := by
  have h := (matrix_exp_deriv d).to_localInverse.hasFDerivAt
  rw [exp_zero] at h
  exact h.comp_hasDerivAt_of_eq 0 hf hz.symm

def halfCayley (Q : Mat d) (y : ℝ) :=
  exp ((1/2 : ℝ) • localLog (coeffC Q Q y 0))

theorem halfCayley_zero (Q : Mat d) : halfCayley Q 0 = 1 := by
  rw [halfCayley,coeffC_zero,localLog_one,smul_zero,exp_zero]

theorem halfCayley_square (Q : Mat d) :
    ∀ᶠ y in 𝓝 0, halfCayley Q y * halfCayley Q y = coeffC Q Q y 0 := by
  have hc := (coeffC_jet Q Q).first.continuousAt
  have ht : Tendsto (fun y => coeffC Q Q y 0) (𝓝 0) (𝓝 1) := by
    simpa only [coeffC_zero] using! hc.tendsto
  filter_upwards [ht.eventually (exp_localLog d)] with y hy
  unfold halfCayley
  rw [←Matrix.exp_add_of_commute _ _ (Commute.refl _),←add_smul,
    show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
  exact hy

theorem halfCayley_deriv (Q : Mat d) :
    HasDerivAt (halfCayley Q) (paperJ d * Q) 0 := by
  have hl := localLog_deriv (coeffC_jet Q Q).first (coeffC_zero Q Q)
  have hs := hl.const_smul (1/2:ℝ)
  have h := (matrix_exp_deriv d).hasFDerivAt.comp_hasDerivAt_of_eq 0 hs
    (by rw [Pi.smul_apply,coeffC_zero,localLog_one,smul_zero])
  have he : (1/2:ℝ) • firstC Q = paperJ d * Q := by
    unfold firstC
    rw [smul_add,←add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
  rw [he] at h
  exact h

#print axioms exp_localLog
#print axioms localLog_diff
#print axioms halfCayley_square
#print axioms halfCayley_deriv
end Flandrin.Graph
