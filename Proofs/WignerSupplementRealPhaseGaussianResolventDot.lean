module
public import WignerSupplementRealPhaseGaussianDot
public import Mathlib.Tactic.NoncommRing

@[expose] public section

/-! Removes the eigenvector choice from the exponential coefficient of
the actual real-symmetric complex Gaussian. The scalar prefactor is
the actual vacuum integral. Consequently the matrix coefficient depends
on L through a rational resolvent, even across repeated eigenvalues,
rather than assuming an analytic choice of eigenvectors. -/
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators
noncomputable section
namespace Wigner.SupplementPV

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def gaussianComplexMatrixDot (L:Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  1+Complex.I • realComplexMatrixDot L

def gaussianResolventDot (L:Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  (gaussianComplexMatrixDot L)⁻¹

theorem realComplexMatrix_mul_dot (A B:Matrix ι ι ℝ) :
    realComplexMatrixDot (A*B)=realComplexMatrixDot A*realComplexMatrixDot B := by
  exact Matrix.map_mul

theorem realComplexMatrix_one_dot :
    realComplexMatrixDot (1:Matrix ι ι ℝ)=1 := by
  ext i j
  by_cases h:i=j
  · subst j; simp [realComplexMatrixDot]
  · simp [realComplexMatrixDot,Matrix.one_apply,h]

theorem realComplexMatrix_transpose_dot (A:Matrix ι ι ℝ) :
    realComplexMatrixDot Aᵀ=(realComplexMatrixDot A)ᵀ := rfl

theorem realComplexMatrix_diagonal_dot («λ»:ι→ℝ) :
    realComplexMatrixDot (Matrix.diagonal «λ»)=Matrix.diagonal (fun i=>(«λ» i:ℂ)) := by
  ext i j
  by_cases h:i=j
  · subst j; simp [realComplexMatrixDot]
  · simp [realComplexMatrixDot,Matrix.diagonal_apply_ne,h]

theorem complexified_orthogonal_dot (U:Matrix ι ι ℝ) (hU:Uᵀ*U=1) :
    (realComplexMatrixDot U)ᵀ * realComplexMatrixDot U=1 := by
  rw [←realComplexMatrix_transpose_dot,←realComplexMatrix_mul_dot,hU,realComplexMatrix_one_dot]

theorem gaussianDiagonalCoeff_ne_zero_dot («λ»:ι→ℝ) (i:ι) :
    gaussianDiagonalCoeffDot «λ» i≠0 := by
  intro h
  have he:=congrArg Complex.re h
  norm_num [gaussianDiagonalCoeffDot,Complex.mul_re] at he

theorem gaussianComplexMatrix_sandwich_dot (U L:Matrix ι ι ℝ) («λ»:ι→ℝ)
    (hU:Uᵀ*U=1) (hD:Uᵀ*L*U=Matrix.diagonal «λ») :
    (realComplexMatrixDot U)ᵀ * gaussianComplexMatrixDot L * realComplexMatrixDot U =
      Matrix.diagonal (gaussianDiagonalCoeffDot «λ») := by
  let W:=realComplexMatrixDot U
  have hW : Wᵀ*W=1:=complexified_orthogonal_dot U hU
  have hd : Wᵀ*realComplexMatrixDot L*W=Matrix.diagonal (fun i=>(«λ» i:ℂ)) := by
    change (realComplexMatrixDot U)ᵀ * realComplexMatrixDot L * realComplexMatrixDot U=_
    rw [←realComplexMatrix_transpose_dot,←realComplexMatrix_mul_dot,←realComplexMatrix_mul_dot,
      hD,realComplexMatrix_diagonal_dot]
  change Wᵀ*(1+Complex.I • realComplexMatrixDot L)*W=_
  rw [Matrix.mul_add,Matrix.add_mul,Matrix.mul_one,Matrix.mul_smul,Matrix.smul_mul,hW,hd]
  ext i j
  by_cases e:i=j
  · subst j; simp [gaussianDiagonalCoeffDot,smul_eq_mul]
  · simp [gaussianDiagonalCoeffDot,Matrix.diagonal_apply_ne _ e,Matrix.one_apply,e]

theorem gaussianComplexMatrix_factor_dot (U L:Matrix ι ι ℝ) («λ»:ι→ℝ)
    (hU:Uᵀ*U=1) (hD:Uᵀ*L*U=Matrix.diagonal «λ») :
    gaussianComplexMatrixDot L=realComplexMatrixDot U*Matrix.diagonal
      (gaussianDiagonalCoeffDot «λ»)*(realComplexMatrixDot U)ᵀ := by
  let W:=realComplexMatrixDot U
  have hW : Wᵀ*W=1:=complexified_orthogonal_dot U hU
  have hw : W*Wᵀ=1:=mul_eq_one_comm.mp hW
  change gaussianComplexMatrixDot L=W*Matrix.diagonal (gaussianDiagonalCoeffDot «λ»)*Wᵀ
  symm
  calc
    _ = W*(Wᵀ*gaussianComplexMatrixDot L*W)*Wᵀ := by rw [gaussianComplexMatrix_sandwich_dot U L «λ» hU hD]
    _ = (W*Wᵀ)*gaussianComplexMatrixDot L*(W*Wᵀ) := by noncomm_ring
    _ = _ := by rw [hw,one_mul,mul_one]

theorem gaussianResolvent_right_inverse_dot (U L:Matrix ι ι ℝ) («λ»:ι→ℝ)
    (hU:Uᵀ*U=1) (hD:Uᵀ*L*U=Matrix.diagonal «λ») :
    gaussianComplexMatrixDot L*(realComplexMatrixDot U*
      Matrix.diagonal (fun i=>(gaussianDiagonalCoeffDot «λ» i)⁻¹)*
        (realComplexMatrixDot U)ᵀ)=1 := by
  let W:=realComplexMatrixDot U
  let D:=Matrix.diagonal (gaussianDiagonalCoeffDot «λ»)
  let Dinv:=Matrix.diagonal (fun i=>(gaussianDiagonalCoeffDot «λ» i)⁻¹)
  have hW : Wᵀ*W=1:=complexified_orthogonal_dot U hU
  have hw : W*Wᵀ=1:=mul_eq_one_comm.mp hW
  have hdiag : D*Dinv=1 := by
    unfold D Dinv
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases e:i=j
    · subst j; simp [mul_inv_cancel₀ (gaussianDiagonalCoeff_ne_zero_dot «λ» i)]
    · simp [Matrix.diagonal_apply_ne _ e,Matrix.one_apply,e]
  have hf:gaussianComplexMatrixDot L=W*D*Wᵀ:=gaussianComplexMatrix_factor_dot U L «λ» hU hD
  change gaussianComplexMatrixDot L*(W*Dinv*Wᵀ)=1
  rw [hf]
  calc
    _ = W*D*(Wᵀ*W)*Dinv*Wᵀ := by noncomm_ring
    _ = W*(D*Dinv)*Wᵀ := by rw [hW,mul_one,Matrix.mul_assoc W D Dinv]
    _ = _ := by rw [hdiag,mul_one,hw]

theorem gaussianResolvent_spectral_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) :
    gaussianResolventDot L=realComplexMatrixDot (gaussianRealFrameDot L h)*
      Matrix.diagonal (fun i=>(gaussianDiagonalCoeffDot h.eigenvalues i)⁻¹)*
        (realComplexMatrixDot (gaussianRealFrameDot L h))ᵀ := by
  exact Matrix.inv_eq_right_inv (gaussianResolvent_right_inverse_dot _ _ _
    (gaussianRealFrame_orthogonal_dot L h) (gaussianRealFrame_diagonal_dot L h))

theorem gaussianComplexMatrix_det_ne_zero_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) :
    (gaussianComplexMatrixDot L).det≠0 := by
  have hh:=congrArg Matrix.det (gaussianResolvent_right_inverse_dot
    (gaussianRealFrameDot L h) L h.eigenvalues
    (gaussianRealFrame_orthogonal_dot L h) (gaussianRealFrame_diagonal_dot L h))
  rw [Matrix.det_mul,Matrix.det_one] at hh
  intro hz
  rw [hz,zero_mul] at hh
  norm_num at hh

theorem gaussianResolvent_exponent_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) (c:ι→ℂ) :
    (∑ i,(gaussianTransformedLinearDot (gaussianRealFrameDot L h) c i)^2 /
      (4*gaussianDiagonalCoeffDot h.eigenvalues i)) =
        (c⬝ᵥ(gaussianResolventDot L*ᵥc))/4 := by
  let W:=realComplexMatrixDot (gaussianRealFrameDot L h)
  let g:=gaussianDiagonalCoeffDot h.eigenvalues
  let u:=Wᵀ*ᵥc
  let D:=Matrix.diagonal (fun i=>(g i)⁻¹)
  have hu:(∑ i,u i^2/(4*g i))=(u⬝ᵥ(D*ᵥu))/4 := by
    unfold D
    rw [dotProduct,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mulVec_diagonal,div_eq_mul_inv,_root_.mul_inv_rev]
    ring
  change (∑ i,u i^2/(4*g i))=_
  rw [hu,gaussianResolvent_spectral_dot]
  congr 1
  change (Wᵀ*ᵥc)⬝ᵥ(D*ᵥ(Wᵀ*ᵥc))=c⬝ᵥ((W*D*Wᵀ)*ᵥc)
  calc
    _ = (D*ᵥ(Wᵀ*ᵥc))⬝ᵥ(Wᵀ*ᵥc) := dotProduct_comm _ _
    _ = c⬝ᵥ(W*ᵥ(D*ᵥ(Wᵀ*ᵥc))) := by
      simpa only [Matrix.transpose_transpose] using
        (dotProduct_transpose_mulVec Wᵀ c (D*ᵥ(Wᵀ*ᵥc))).symm
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

def gaussianVacuumIntegralDot (L:Matrix ι ι ℝ) : ℂ :=
  ∫ x:ι→ℝ,realPhaseGaussianDot L 0 x

/-- Exact Gaussian completion of squares in the actual real integral,
with no arbitrary frame-dependent exponent or branch choice. -/
theorem realPhaseGaussian_resolvent_integral_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) (c:ι→ℂ) :
    (∫ x:ι→ℝ,realPhaseGaussianDot L c x)=gaussianVacuumIntegralDot L *
      Complex.exp ((c⬝ᵥ(gaussianResolventDot L*ᵥc))/4) := by
  rw [realPhaseGaussian_integral_dot L h c,gaussianResolvent_exponent_dot L h c]
  unfold gaussianVacuumIntegralDot
  rw [realPhaseGaussian_integral_dot L h 0]
  simp [gaussianTransformedLinearDot]

#print axioms realComplexMatrix_mul_dot
#print axioms realComplexMatrix_one_dot
#print axioms realComplexMatrix_transpose_dot
#print axioms realComplexMatrix_diagonal_dot
#print axioms complexified_orthogonal_dot
#print axioms gaussianDiagonalCoeff_ne_zero_dot
#print axioms gaussianComplexMatrix_sandwich_dot
#print axioms gaussianComplexMatrix_factor_dot
#print axioms gaussianResolvent_right_inverse_dot
#print axioms gaussianResolvent_spectral_dot
#print axioms gaussianComplexMatrix_det_ne_zero_dot
#print axioms gaussianResolvent_exponent_dot
#print axioms realPhaseGaussian_resolvent_integral_dot
end Wigner.SupplementPV

