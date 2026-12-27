module
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic

@[expose] public section

/-! Actual multivariate complex Gaussian with real symmetric quadratic
phase. No complex contour shift is postulated: a real orthogonal
spectral change of variables reduces it to the actual absolutely
integrable one-dimensional Gaussian formulas of Mathlib. This is
the Gaussian integral needed by Supplement (5.4), for arbitrary
symmetric L (not merely positive or simultaneously diagonal). -/
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators

noncomputable section
namespace Wigner.SupplementPV

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

def gaussianRealFrameDot (L:Matrix ι ι ℝ) (h:L.IsHermitian) : Matrix ι ι ℝ :=
  h.eigenvectorUnitary

theorem gaussianRealFrame_orthogonal_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) :
    (gaussianRealFrameDot L h)ᵀ*gaussianRealFrameDot L h=1 := by
  simpa only [gaussianRealFrameDot,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Unitary.coe_star_mul_self h.eigenvectorUnitary)

theorem gaussianRealFrame_diagonal_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) :
    (gaussianRealFrameDot L h)ᵀ*L*gaussianRealFrameDot L h=Matrix.diagonal h.eigenvalues := by
  simpa only [gaussianRealFrameDot,Unitary.conjStarAlgAut_star_apply,Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial,RCLike.ofReal_real_eq_id,Function.id_comp] using
    h.conjStarAlgAut_star_eigenvectorUnitary

theorem realOrthogonal_abs_det_dot (U:Matrix ι ι ℝ) (hU:Uᵀ*U=1) :
    |U.det|=1 := by
  have hd : U.det^2=1 := by
    calc
      U.det^2 = (Uᵀ*U).det := by rw [Matrix.det_mul,Matrix.det_transpose,pow_two]
      _ = 1 := by rw [hU,Matrix.det_one]
  rcases sq_eq_one_iff.mp hd with hd|hd <;> simp [hd]

theorem realOrthogonal_measurePreserving_dot (U:Matrix ι ι ℝ) (hU:Uᵀ*U=1) :
    MeasurePreserving (fun x:ι→ℝ=>U*ᵥx) (volume:Measure (ι→ℝ)) volume := by
  have hdet:=realOrthogonal_abs_det_dot U hU
  have hdet0 : U.det≠0 := by
    intro hh
    rw [hh,abs_zero] at hdet
    norm_num at hdet
  have hf : LinearMap.det U.mulVecLin≠0 := by rwa [Matrix.det_mulVecLin]
  refine ⟨U.mulVecLin.toContinuousLinearMap.continuous.measurable,?_⟩
  change Measure.map U.mulVecLin volume=volume
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hf,
    Matrix.det_mulVecLin,abs_inv,hdet]
  simp

def realOrthogonalEquivDot (U:Matrix ι ι ℝ) (hU:Uᵀ*U=1) :
    (ι→ℝ)≃ₗ[ℝ](ι→ℝ) :=
  letI : Invertible U := (U.isUnit_iff_isUnit_det.mpr
    (isUnit_iff_ne_zero.mpr (by
      intro h
      have hh:=realOrthogonal_abs_det_dot U hU
      rw [h,abs_zero] at hh
      norm_num at hh))).invertible
  U.toLinearEquiv' (inferInstance)

theorem realOrthogonal_integral_dot (U:Matrix ι ι ℝ) (hU:Uᵀ*U=1)
    (f:(ι→ℝ)→ℂ) : (∫ x:ι→ℝ,f (U*ᵥx))=∫ x:ι→ℝ,f x := by
  let E:=realOrthogonalEquivDot U hU
  have hm : MeasurableEmbedding (fun x:ι→ℝ=>U*ᵥx) :=
    E.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  exact (realOrthogonal_measurePreserving_dot U hU).integral_comp hm f

theorem realOrthogonal_integrable_iff_dot (U:Matrix ι ι ℝ) (hU:Uᵀ*U=1)
    (f:(ι→ℝ)→ℂ) :
    Integrable (fun x:ι→ℝ=>f (U*ᵥx)) ↔ Integrable f := by
  let E:=realOrthogonalEquivDot U hU
  have hm : MeasurableEmbedding (fun x:ι→ℝ=>U*ᵥx) :=
    E.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  exact (realOrthogonal_measurePreserving_dot U hU).integrable_comp_emb hm

theorem realQuadratic_transport_dot (U L:Matrix ι ι ℝ) (x:ι→ℝ) :
    (U*ᵥx)⬝ᵥ(L*ᵥ(U*ᵥx))=x⬝ᵥ((Uᵀ*L*U)*ᵥx) := by
  calc
    _ = (L*ᵥ(U*ᵥx))⬝ᵥ(U*ᵥx) := dotProduct_comm _ _
    _ = x⬝ᵥ(Uᵀ*ᵥ(L*ᵥ(U*ᵥx))) := (dotProduct_transpose_mulVec U x _).symm
    _ = _ := by rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec]

theorem realOrthogonal_normsq_dot (U:Matrix ι ι ℝ) (hU:Uᵀ*U=1) (x:ι→ℝ) :
    (∑ i,(U*ᵥx) i^2)=∑ i,x i^2 := by
  calc
    _ = (U*ᵥx)⬝ᵥ(1*ᵥ(U*ᵥx)) := by simp [dotProduct,pow_two]
    _ = x⬝ᵥ((Uᵀ*1*U)*ᵥx) := realQuadratic_transport_dot U 1 x
    _ = _ := by rw [Matrix.mul_one,hU,Matrix.one_mulVec];simp [dotProduct,pow_two]

theorem realDiagonal_quadratic_dot («λ»:ι→ℝ) (x:ι→ℝ) :
    x⬝ᵥ(Matrix.diagonal «λ»*ᵥx)=∑ i,«λ» i*x i^2 := by
  simp only [dotProduct,Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

def realComplexMatrixDot (U:Matrix ι ι ℝ) : Matrix ι ι ℂ :=
  U.map Complex.ofRealHom

def gaussianTransformedLinearDot (U:Matrix ι ι ℝ) (c:ι→ℂ) : ι→ℂ :=
  (realComplexMatrixDot U)ᵀ*ᵥc

theorem gaussianTransformedLinear_identity_dot (U:Matrix ι ι ℝ) (c:ι→ℂ) (x:ι→ℝ) :
    (∑ i,c i*((U*ᵥx) i:ℂ))=∑ i,gaussianTransformedLinearDot U c i*(x i:ℂ) := by
  have hc : (fun i=>(↑((U*ᵥx) i):ℂ)) = realComplexMatrixDot U *ᵥ (fun i=>(x i:ℂ)) := by
    ext i
    simp [realComplexMatrixDot,Matrix.mulVec,dotProduct]
  change c⬝ᵥ(fun i=>(↑((U*ᵥx) i):ℂ)) = gaussianTransformedLinearDot U c⬝ᵥ(fun i=>(x i:ℂ))
  rw [hc]
  rw [gaussianTransformedLinearDot,dotProduct_comm ((realComplexMatrixDot U)ᵀ*ᵥc)]
  exact (dotProduct_transpose_mulVec (realComplexMatrixDot U) (fun i=>(x i:ℂ)) c).symm

def realPhaseGaussianDot (L:Matrix ι ι ℝ) (c:ι→ℂ) (x:ι→ℝ) : ℂ :=
  Complex.exp (-(∑ i,(x i:ℂ)^2)-Complex.I*((x⬝ᵥ(L*ᵥx):ℝ):ℂ)+∑ i,c i*(x i:ℂ))

def gaussianDiagonalCoeffDot («λ»:ι→ℝ) (i:ι) : ℂ := 1+Complex.I*(«λ» i:ℂ)

theorem realPhaseGaussian_transport_dot (U L:Matrix ι ι ℝ) («λ»:ι→ℝ)
    (hU:Uᵀ*U=1) (hD:Uᵀ*L*U=Matrix.diagonal «λ») (c:ι→ℂ) (x:ι→ℝ) :
    realPhaseGaussianDot L c (U*ᵥx) =
      Complex.exp (-(∑ i,gaussianDiagonalCoeffDot «λ» i*(x i:ℂ)^2)+
        ∑ i,gaussianTransformedLinearDot U c i*(x i:ℂ)) := by
  have hn : (∑ i,((U*ᵥx) i:ℂ)^2) = ∑ i,(x i:ℂ)^2 := by
    exact_mod_cast realOrthogonal_normsq_dot U hU x
  have hq : (((U*ᵥx)⬝ᵥ(L*ᵥ(U*ᵥx)):ℝ):ℂ)=∑ i,(«λ» i:ℂ)*(x i:ℂ)^2 := by
    have hr:=realQuadratic_transport_dot U L x
    rw [hD,realDiagonal_quadratic_dot] at hr
    exact_mod_cast hr
  unfold realPhaseGaussianDot gaussianDiagonalCoeffDot
  rw [hn,hq,gaussianTransformedLinear_identity_dot]
  congr 1
  simp only [add_mul,one_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum]
  ring

/-- Genuine absolutely integrable arbitrary real symmetric phase. -/
theorem realPhaseGaussian_integrable_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) (c:ι→ℂ) :
    Integrable (realPhaseGaussianDot L c) := by
  let U:=gaussianRealFrameDot L h
  let «λ»:=h.eigenvalues
  have hU:=gaussianRealFrame_orthogonal_dot L h
  have hD:=gaussianRealFrame_diagonal_dot L h
  apply (realOrthogonal_integrable_iff_dot U hU _).mp
  simp_rw [realPhaseGaussian_transport_dot U L «λ» hU hD]
  apply GaussianFourier.integrable_cexp_neg_sum_mul_add
  intro i
  simp [gaussianDiagonalCoeffDot,Complex.mul_re]

/-- Exact spectral Gaussian evaluation, with the square root of each
positive-real-part Gaussian coefficient continued individually.
The eigenframe is a genuine orthogonal change of variables, not a
simultaneous diagonalization assumption on the two phase matrices. -/
theorem realPhaseGaussian_integral_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) (c:ι→ℂ) :
    (∫ x:ι→ℝ,realPhaseGaussianDot L c x)=
      (∏ i,((Real.pi:ℂ)/gaussianDiagonalCoeffDot h.eigenvalues i)^(1/2:ℂ))*
        Complex.exp (∑ i,(gaussianTransformedLinearDot (gaussianRealFrameDot L h) c i)^2 /
          (4*gaussianDiagonalCoeffDot h.eigenvalues i)) := by
  let U:=gaussianRealFrameDot L h
  let «λ»:=h.eigenvalues
  have hU:=gaussianRealFrame_orthogonal_dot L h
  have hD:=gaussianRealFrame_diagonal_dot L h
  rw [← realOrthogonal_integral_dot U hU (realPhaseGaussianDot L c)]
  simp_rw [realPhaseGaussian_transport_dot U L «λ» hU hD]
  have hb (i:ι) : 0<(gaussianDiagonalCoeffDot «λ» i).re := by
    simp [gaussianDiagonalCoeffDot,Complex.mul_re]
  rw [GaussianFourier.integral_cexp_neg_sum_mul_add hb,Finset.prod_mul_distrib,← Complex.exp_sum]

#print axioms gaussianRealFrame_orthogonal_dot
#print axioms gaussianRealFrame_diagonal_dot
#print axioms realOrthogonal_abs_det_dot
#print axioms realOrthogonal_measurePreserving_dot
#print axioms realOrthogonal_integral_dot
#print axioms realOrthogonal_integrable_iff_dot
#print axioms realQuadratic_transport_dot
#print axioms realOrthogonal_normsq_dot
#print axioms realDiagonal_quadratic_dot
#print axioms gaussianTransformedLinear_identity_dot
#print axioms realPhaseGaussian_transport_dot
#print axioms realPhaseGaussian_integrable_dot
#print axioms realPhaseGaussian_integral_dot
end Wigner.SupplementPV

