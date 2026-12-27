module
public import WignerSupplementOneAxisWordDot
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Tactic

@[expose] public section

/-! The explicit Jacobian is the actual derivative of the limiting
word, not a guessed independent matrix. -/
noncomputable section
namespace Wigner.SupplementLine
open Matrix
open scoped Matrix ContDiff

def lineWordJacobian (F : LineRawPoint → LineRawPoint) (t : LineRawPoint) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => fderiv ℝ F t (Pi.single j (1:ℝ)) i

theorem lineLimitWordPolynomial_smooth_dot :
    ContDiff ℝ ∞ lineLimitWordPolynomial := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [lineLimitWordPolynomial,lineLimitZPolynomial] <;> fun_prop

def linePairDerivative (t u : LineRawPoint) (i j : Fin 4) : ℝ :=
  u i*(t j)^2+t i*(2*t j*u j)-
    (2*t i*u i)*t j-(t i)^2*u j

theorem lineLimitWord_directional_component_dot (t u : LineRawPoint) (i : Fin 4) :
    HasDerivAt (fun h : ℝ => lineLimitWordPolynomial (t+h • u) i)
      ((lineLimitJacobian t *ᵥ u) i) 0 := by
  have h (j : Fin 4) :
      HasDerivAt (fun h : ℝ => (t+h • u) j) (u j) 0 := by
    convert (hasDerivAt_const (0:ℝ) (t j)).add
      ((hasDerivAt_id (0:ℝ)).mul_const (u j)) using 1 <;>
      simp [Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> rfl
  have hp (j k : Fin 4) :
      HasDerivAt
        (fun h : ℝ => (t+h • u) j*((t+h • u) k)^2-
          ((t+h • u) j)^2*(t+h • u) k)
        (linePairDerivative t u j k) 0 := by
    convert ((h j).mul ((h k).pow 2)).sub (((h j).pow 2).mul (h k)) using 1 <;>
      simp [linePairDerivative] <;> ring
  fin_cases i
  · convert (((h 0).sub (h 1)).add (h 2)).sub (h 3) using 1 <;>
      (try funext z) <;>
      simp [lineLimitWordPolynomial,lineLimitJacobian,Matrix.mulVec,dotProduct,
        Fin.sum_univ_succ] <;> ring
  · convert ((((h 0).pow 2).sub ((h 1).pow 2)).add ((h 2).pow 2)).sub ((h 3).pow 2)
      using 1 <;>
      (try funext z) <;>
      simp [lineLimitWordPolynomial,lineLimitJacobian,Matrix.mulVec,dotProduct,
        Fin.sum_univ_succ] <;> ring
  · convert ((((h 0).pow 3).sub ((h 1).pow 3)).add ((h 2).pow 3)).sub ((h 3).pow 3)
      using 1 <;>
      (try funext z) <;>
      simp [lineLimitWordPolynomial,lineLimitJacobian,Matrix.mulVec,dotProduct,
        Fin.sum_univ_succ] <;> ring
  · convert ((((((hp 0 1).neg.add (hp 0 2)).sub (hp 0 3)).sub (hp 1 2)).add
        (hp 1 3)).sub (hp 2 3)).div_const 2 using 1 <;>
      (try funext z) <;>
      simp [lineLimitWordPolynomial,lineLimitZPolynomial,linePairDerivative,
        lineLimitJacobian,lineLimitZRow,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] <;> ring

theorem lineLimitWordJacobian_eq_dot (t : LineRawPoint) :
    lineWordJacobian lineLimitWordPolynomial t=lineLimitJacobian t := by
  ext i j
  let u : LineRawPoint := Pi.single j 1
  have hp : HasDerivAt (fun h : ℝ => t+h • u) u 0 := by
    convert (hasDerivAt_const (0:ℝ) t).add
      ((hasDerivAt_id (0:ℝ)).smul_const u) using 1 <;> simp <;> rfl
  have hf : DifferentiableAt ℝ lineLimitWordPolynomial
      ((fun h : ℝ => t+h • u) 0) :=
    lineLimitWordPolynomial_smooth_dot.differentiable (by simp) _
  have hd := hf.hasFDerivAt.comp_hasDerivAt 0 hp
  have hi := (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4 => ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hd
  have he := (lineLimitWord_directional_component_dot t u i).unique hi
  simp only [zero_smul, add_zero] at he
  change (lineLimitJacobian t *ᵥ u) i=
    fderiv ℝ lineLimitWordPolynomial t u i at he
  change fderiv ℝ lineLimitWordPolynomial t u i=lineLimitJacobian t i j
  rw [←he]
  simp [Matrix.mulVec,dotProduct,u,Pi.single_apply]

theorem lineActualLimitWordJacobian_eq_dot (t : LineRawPoint) :
    lineWordJacobian lineLimitPlusWord t=lineLimitJacobian t := by
  rw [show lineLimitPlusWord=lineLimitWordPolynomial from
    funext lineLimitPlusWord_poly_dot]
  exact lineLimitWordJacobian_eq_dot t

#print axioms lineLimitWordPolynomial_smooth_dot
#print axioms lineLimitWord_directional_component_dot
#print axioms lineLimitWordJacobian_eq_dot
#print axioms lineActualLimitWordJacobian_eq_dot
end Wigner.SupplementLine
end
