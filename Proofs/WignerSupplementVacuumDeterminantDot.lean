module
public import WignerSupplementCoherentOriginDot
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section

/-! Exact physical vacuum scalar squared determinant and continuity.
The determinant identity is independent of the choice and ordering of
spectral eigenvectors. The continuity proof uses an explicit Gaussian
majorant independent of the actual real phase matrix. -/
open Complex MeasureTheory Matrix Filter
open scoped Matrix BigOperators Topology Matrix.Norms.Elementwise
noncomputable section
namespace Wigner.SupplementPV

variable {ι:Type*} [Fintype ι] [DecidableEq ι]

theorem gaussianComplexMatrix_det_product_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) :
    (gaussianComplexMatrixDot L).det=∏ i,gaussianDiagonalCoeffDot h.eigenvalues i := by
  let U:=gaussianRealFrameDot L h
  let W:=realComplexMatrixDot U
  have hw : Wᵀ*W=1:=complexified_orthogonal_dot U (gaussianRealFrame_orthogonal_dot L h)
  have hd:=congrArg Matrix.det hw
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_one] at hd
  have hfactor:=gaussianComplexMatrix_factor_dot U L h.eigenvalues
    (gaussianRealFrame_orthogonal_dot L h) (gaussianRealFrame_diagonal_dot L h)
  rw [hfactor,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
  change W.det*(∏ i,gaussianDiagonalCoeffDot h.eigenvalues i)*W.det=_
  calc
    _ = (W.det*W.det)*(∏ i,gaussianDiagonalCoeffDot h.eigenvalues i) := by ring
    _ = _ := by rw [hd,one_mul]

theorem complexHalfPower_square_dot (z:ℂ) : (z^(1/2:ℂ))^2=z := by
  rw [← Complex.cpow_nat_mul]
  norm_num [Complex.cpow_one]

theorem gaussianVacuumIntegral_square_det_dot (L:Matrix ι ι ℝ) (h:L.IsHermitian) :
    (gaussianVacuumIntegralDot L)^2*(gaussianComplexMatrixDot L).det=
      (Real.pi:ℂ)^(Fintype.card ι) := by
  unfold gaussianVacuumIntegralDot
  rw [realPhaseGaussian_integral_dot L h 0,gaussianComplexMatrix_det_product_dot L h]
  simp only [gaussianTransformedLinearDot,Matrix.mulVec_zero,Pi.zero_apply,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,Finset.sum_const_zero,Complex.exp_zero,mul_one]
  rw [← Finset.prod_pow,← Finset.prod_mul_distrib]
  calc
    _ = ∏ i:ι,(Real.pi:ℂ) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [complexHalfPower_square_dot,div_mul_cancel₀ _ (gaussianDiagonalCoeff_ne_zero_dot h.eigenvalues i)]
    _ = _ := by rw [Finset.prod_const,Finset.card_univ]

theorem gaussianVacuumIntegral_norm_majorant_dot (L:Matrix ι ι ℝ) (x:ι→ℝ) :
    ‖realPhaseGaussianDot L 0 x‖=‖realPhaseGaussianDot (0:Matrix ι ι ℝ) 0 x‖ := by
  unfold realPhaseGaussianDot
  simp [Complex.norm_exp,Complex.mul_re]

theorem gaussianVacuumIntegral_continuous_dot :
    Continuous (gaussianVacuumIntegralDot (ι:=ι)) := by
  unfold gaussianVacuumIntegralDot
  letI : FirstCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  apply MeasureTheory.continuous_of_dominated (bound:=fun x:ι→ℝ=>
    ‖realPhaseGaussianDot (0:Matrix ι ι ℝ) 0 x‖)
  · intro L
    have hc : Continuous (realPhaseGaussianDot L 0) := by
      unfold realPhaseGaussianDot Matrix.mulVec dotProduct
      fun_prop
    exact hc.stronglyMeasurable.aestronglyMeasurable
  · intro L
    exact ae_of_all _ fun x=>(gaussianVacuumIntegral_norm_majorant_dot L x).le
  · exact (realPhaseGaussian_integrable_dot (0:Matrix ι ι ℝ) (by simp) 0).norm
  · exact ae_of_all _ fun x=>show Continuous (fun L:Matrix ι ι ℝ=>realPhaseGaussianDot L 0 x) by
      unfold realPhaseGaussianDot Matrix.mulVec dotProduct
      fun_prop

def normalizedVacuumFixedFactorDot (d:ℕ) : ℂ :=
  (Flandrin.gramMass d:ℂ)⁻¹*rawPacketWignerConstantDot^d

theorem normalizedVacuum_factor_dot {d:ℕ} (L:Matrix (Flandrin.IndexP d) (Flandrin.IndexP d) ℝ) :
    normalizedCoherentVacuumDot L=normalizedVacuumFixedFactorDot d*gaussianVacuumIntegralDot L := by
  unfold normalizedCoherentVacuumDot
  rw [normalizedCoherentWeyl_raw_dot,rawCoherentWeyl_gaussian_dot]
  have hp : coherentParamDot (0:Fin d→ℂ)=0 := by ext i;simp [coherentParamDot]
  have hl : rawPacketLinearDot (0:Fin d→ℂ) 0=0 := by ext i;cases i <;> simp [rawPacketLinearDot]
  rw [hp,hl]
  simp only [rawPacketCrossDot,Pi.zero_apply,map_zero,zero_mul,Finset.sum_const_zero,mul_zero,
    Complex.exp_zero,mul_one,normalizedVacuumFixedFactorDot,gaussianVacuumIntegralDot,mul_assoc]

theorem gaussianComplexMatrix_zero_dot (ι:Type*) [Fintype ι] [DecidableEq ι] :
    gaussianComplexMatrixDot (0:Matrix ι ι ℝ)=1 := by
  have hzero : realComplexMatrixDot (0:Matrix ι ι ℝ)=0 := by ext i j;simp [realComplexMatrixDot]
  simp [gaussianComplexMatrixDot,hzero]

theorem normalizedVacuumFixedFactor_square_dot (d:ℕ) :
    (normalizedVacuumFixedFactorDot d)^2*(Real.pi:ℂ)^(Fintype.card (Flandrin.IndexP d))=1 := by
  have h := gaussianVacuumIntegral_square_det_dot
    (0:Matrix (Flandrin.IndexP d) (Flandrin.IndexP d) ℝ) (by simp)
  rw [gaussianComplexMatrix_zero_dot,Matrix.det_one,mul_one] at h
  have hv:=normalizedVacuum_factor_dot (0:Matrix (Flandrin.IndexP d) (Flandrin.IndexP d) ℝ)
  rw [normalizedCoherentVacuum_zero_dot] at hv
  calc
    _ = (normalizedVacuumFixedFactorDot d)^2*
          (gaussianVacuumIntegralDot (0:Matrix (Flandrin.IndexP d) (Flandrin.IndexP d) ℝ))^2 := by rw [h]
    _ = (normalizedVacuumFixedFactorDot d *
          gaussianVacuumIntegralDot (0:Matrix (Flandrin.IndexP d) (Flandrin.IndexP d) ℝ))^2 := by ring
    _ = _ := by rw [←hv,one_pow]

/-- Physical normalization fixes the arbitrary phase at L=0. This
squared identity is exact for every symmetric L and has no sign choice. -/
theorem normalizedVacuum_square_det_dot {d:ℕ} (L:Matrix (Flandrin.IndexP d) (Flandrin.IndexP d) ℝ)
    (h:L.IsHermitian) :
    (normalizedCoherentVacuumDot L)^2*(gaussianComplexMatrixDot L).det=1 := by
  rw [normalizedVacuum_factor_dot]
  calc
    _ = (normalizedVacuumFixedFactorDot d)^2 *
      ((gaussianVacuumIntegralDot L)^2*(gaussianComplexMatrixDot L).det) := by ring
    _ = _ := by rw [gaussianVacuumIntegral_square_det_dot L h,normalizedVacuumFixedFactor_square_dot]

theorem normalizedVacuum_continuous_dot (d:ℕ) :
    Continuous (normalizedCoherentVacuumDot (d:=d)) := by
  change Continuous (fun L:Matrix (Flandrin.IndexP d) (Flandrin.IndexP d) ℝ=>normalizedCoherentVacuumDot L)
  simp_rw [normalizedVacuum_factor_dot]
  exact continuous_const.mul gaussianVacuumIntegral_continuous_dot

#print axioms gaussianComplexMatrix_det_product_dot
#print axioms complexHalfPower_square_dot
#print axioms gaussianVacuumIntegral_square_det_dot
#print axioms gaussianVacuumIntegral_norm_majorant_dot
#print axioms gaussianVacuumIntegral_continuous_dot
#print axioms normalizedVacuum_factor_dot
#print axioms gaussianComplexMatrix_zero_dot
#print axioms normalizedVacuumFixedFactor_square_dot
#print axioms normalizedVacuum_square_det_dot
#print axioms normalizedVacuum_continuous_dot
end Wigner.SupplementPV

