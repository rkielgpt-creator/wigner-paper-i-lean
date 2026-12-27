module
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! Cayley derivative and the literal axis curvature sign of Supplement
(5.1),(5.3). A is the finite-dimensional Lie matrix JL (or its
Euclidean continuous linear operator).  Exact ordered products are
essential when P,Q do not commute.  The final positivity avoids a
choice-dependent Williamson expansion: -P(JP)^2 is (JP)ᵀP(JP)>0.
This is the finite-dimensional Lie computation before applying the
metaplectic differential on Schwartz vectors. -/

namespace Wigner.SupplementPV

section Ring

variable {R : Type*} [Ring R]

theorem cayley_derivative_algebra_dot (A D S : R) (hS : S*(1-A)=1) :
    (S*D*S)*(1+A)+S*D = S*D*S+S*D*S := by
  have hs : S*(1+A)+1=S+S := calc
    _ = S*(1+A)+S*(1-A) := by rw [hS]
    _ = _ := by noncomm_ring
  calc
    _ = S*D*(S*(1+A)+1) := by noncomm_ring
    _ = _ := by rw [hs]; noncomm_ring

/-- Actual body velocity C⁻¹C' from C=(1-A)⁻¹(1+A). -/
theorem cayley_body_derivative_algebra_dot (A D S T : R) (hS : (1-A)*S=1) :
    (T*(1-A))*(S*D*S+S*D*S)=T*D*S+T*D*S := by
  calc
    _ = T*((1-A)*S)*D*S+T*((1-A)*S)*D*S := by noncomm_ring
    _ = _ := by rw [hS,mul_one]

/-- If J²=-1 and A=JL, the identities J(1+JL)=(1+LJ)J
give J(1+JL)⁻¹ J=-(1+LJ)⁻¹. No commutativity assumption. -/
theorem cayley_resolvent_J_transport_dot (J L T V : R)
    (hJ : J*J = -1) (hT : (1+J*L)*T=1) (hV : V*(1+L*J)=1) :
    J*T*J = -V := by
  have hcomm : J*(1+J*L)=(1+L*J)*J := by
    calc
      _ = J+(J*J)*L := by noncomm_ring
      _ = J+L*(J*J) := by rw [hJ]; noncomm_ring
      _ = _ := by noncomm_ring
  have hJT : J*T = V*J := calc
    _ = (V*(1+L*J))*J*T := by rw [hV,one_mul]
    _ = V*((1+L*J)*J)*T := by noncomm_ring
    _ = V*(J*(1+J*L))*T := by rw [hcomm]
    _ = V*J*((1+J*L)*T) := by noncomm_ring
    _ = _ := by rw [hT,mul_one]
  rw [hJT,mul_assoc,hJ]
  noncomm_ring

end Ring

section NormedAlgebra

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [HasSummableGeomSeries R]

/-- Actual derivative of the Cayley map in a Banach operator algebra,
with no inverse derivative assumption. IsUnit is the actual resolvent
condition, automatic sufficiently near A=0. -/
theorem cayley_hasDerivAt_dot (A : ℝ→R) (t : ℝ) (D : R)
    (hA : HasDerivAt A D t) (hUnit : IsUnit (1-A t)) :
    HasDerivAt (fun x => Ring.inverse (1-A x)*(1+A x))
      (Ring.inverse (1-A t)*D*Ring.inverse (1-A t) +
        Ring.inverse (1-A t)*D*Ring.inverse (1-A t)) t := by
  obtain ⟨u,hu⟩ := hUnit
  let S := Ring.inverse (1-A t)
  have hS : S = ((u⁻¹ : Rˣ):R) := by
    dsimp [S]
    rw [← hu,Ring.inverse_unit]
  have hunitS : S*(1-A t)=1 := by
    rw [hS,←hu,Units.inv_mul]
  have hden : HasDerivAt (fun x => 1-A x) (-D) t := by
    exact HasDerivAt.const_sub 1 hA
  have hi := (hasFDerivAt_ringInverse (𝕜 := ℝ) u).comp_hasDerivAt_of_eq t hden hu
  have hInv : HasDerivAt (fun x => Ring.inverse (1-A x)) (S*D*S) t := by
    convert hi using 1
    · rfl
    change S*D*S = -(((u⁻¹ : Rˣ):R)*(-D)*((u⁻¹ : Rˣ):R))
    rw [hS,mul_neg,neg_mul,neg_neg]
  have hnum : HasDerivAt (fun x => 1+A x) D t := by
    exact hA.const_add 1
  have h := hInv.mul hnum
  change HasDerivAt (fun x => Ring.inverse (1-A x)*(1+A x)) (S*D*S+S*D*S) t
  rw [← cayley_derivative_algebra_dot (A t) D S hunitS]
  exact h

end NormedAlgebra

section RealMatrix

open Matrix
open scoped Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The literal negative quadratic generator matrix is symmetric.
A=LJ convention is not swapped: S=(I−JL)⁻¹, V=Sᵀ=(I+LJ)⁻¹.
The actual generator is −Sᵀ P S. -/
theorem cayley_generator_symmetric_formula_dot
    (J L P S T V : Matrix n n ℝ)
    (hJ : J*J = -1) (hT : (1+J*L)*T=1) (hV : V*(1+L*J)=1)
    (hVS : V=Sᵀ) :
    J*T*J*P*S = -(Sᵀ*P*S) := by
  rw [cayley_resolvent_J_transport_dot J L T V hJ hT hV,hVS]
  noncomm_ring

omit [DecidableEq n] in
/-- Exact quadratic-axis second Taylor coefficient.  The first order
term is zero, and the second order term is −PJPJP.
This is the coefficient of -Sᵀ P S with S=1+x JP+x²(JP)^2. -/
theorem cayley_axis_generator_linear_coeff_dot (P J : Matrix n n ℝ) :
    -((-P*J)*P+P*(J*P)) = 0 := by noncomm_ring

omit [DecidableEq n] in
theorem cayley_axis_generator_quadratic_coeff_dot (P J : Matrix n n ℝ) :
    -((P*J)*(P*J)*P+(-P*J)*P*(J*P)+P*(J*P)*(J*P))
      = -(P*(J*P)*(J*P)) := by noncomm_ring

/-- Uniform positivity at the origin follows directly from a positive
quadratic and canonical invertible J. The actual second derivative is
twice this positive matrix; no diagonalization of P is necessary here. -/
theorem cayley_axis_generator_curvature_posDot (P J : Matrix n n ℝ)
    (hP : P.PosDef) (hJ : Jᵀ=-J) (hJinv : IsUnit J.det) :
    (-(P*(J*P)*(J*P)) + -(P*(J*P)*(J*P))).PosDef := by
  have hPinv : IsUnit P.det := isUnit_iff_ne_zero.mpr hP.det_pos.ne'
  have hB : IsUnit (J*P).det := by rw [Matrix.det_mul];exact hJinv.mul hPinv
  have hB' : Function.Injective (J*P).mulVec := Matrix.mulVec_injective_iff_isUnit.mpr
    ((J*P).isUnit_iff_isUnit_det.mpr hB)
  have h := hP.conjTranspose_mul_mul_same hB'
  have hPt : Pᵀ=P := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hP.isHermitian.eq
  have heq : (J*P)ᴴ*P*(J*P)=-(P*(J*P)*(J*P)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.transpose_mul,hJ,hPt]
    noncomm_ring
  rw [heq] at h
  exact h.add h

theorem canonical_cayley_axis_generator_curvature_dot {d:ℕ}
    (P : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) (hP : P.PosDef) :
    (-(P*(Matrix.J (Fin d) ℝ*P)*(Matrix.J (Fin d) ℝ*P)) +
     -(P*(Matrix.J (Fin d) ℝ*P)*(Matrix.J (Fin d) ℝ*P))).PosDef :=
  cayley_axis_generator_curvature_posDot P (Matrix.J (Fin d) ℝ) hP
    (Matrix.J_transpose _ _) (Matrix.isUnit_det_J _ _)

end RealMatrix

#print axioms cayley_derivative_algebra_dot
#print axioms cayley_body_derivative_algebra_dot
#print axioms cayley_resolvent_J_transport_dot
#print axioms cayley_hasDerivAt_dot
#print axioms cayley_generator_symmetric_formula_dot
#print axioms cayley_axis_generator_linear_coeff_dot
#print axioms cayley_axis_generator_quadratic_coeff_dot
#print axioms cayley_axis_generator_curvature_posDot
#print axioms canonical_cayley_axis_generator_curvature_dot

end Wigner.SupplementPV

