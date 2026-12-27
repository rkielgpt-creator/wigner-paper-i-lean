module
public import SupplementGraphGaussian

@[expose] public section

noncomputable section
namespace Flandrin.Graph
open Complex MeasureTheory Filter Metric Wigner.SupplementPV
open scoped Real Topology ComplexInnerProductSpace ComplexConjugate

variable {d : ℕ}

open scoped Matrix FourierTransform SchwartzMap

def freq (d : ℕ) := (-2/π) • paperJ d

theorem freq_det (d : ℕ) : (freq d).det ≠ 0 := by
  have hj : paperJ d * paperJ d = -(1 : Mat d) := by
    rw [paperJ_eq,Matrix.neg_mul,Matrix.mul_neg,neg_neg,Matrix.J_squared]
  have hc := congrArg Matrix.det hj
  rw [Matrix.det_mul,Matrix.det_neg,Matrix.det_one] at hc
  have hp : (paperJ d).det ≠ 0 := by
    intro h
    rw [h,zero_mul] at hc
    exact (mul_ne_zero (pow_ne_zero _ (by norm_num)) one_ne_zero) hc.symm
  rw [freq,Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero (by norm_num) Real.pi_ne_zero)) hp

theorem freq_inner (x s : Phase d) :
    inner ℝ (WithLp.toLp 2 x : Eucl d) (WithLp.toLp 2 (freq d *ᵥ s)) =
      (-2/π) * omega x s := by
  rw [PiLp.inner_apply,freq,Matrix.smul_mulVec,omega,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp
  ring

theorem element_opposite (L : Mat d) (s : Phase d) :
    coherentElement (element L) s (-s) = 𝓕 (gaussian L) (WithLp.toLp 2 (freq d *ᵥ s)) := by
  rw [coherent_integral,SchwartzMap.fourier_coe,Real.fourier_eq]
  have hs := PiLp.volume_preserving_toLp (JIx d)
  rw [←hs.integral_comp (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : JIx d => ℝ)).symm.toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [coherent_wave,gaussian_apply,freq_inner,Circle.smul_def,Real.fourierChar_apply,smul_eq_mul]
  have h₁ : omega x (s - -s) = 2 * omega x s := by
    rw [sub_neg_eq_add,omega,Matrix.mulVec_add,dotProduct_add,omega,two_mul]
  have h₂ : omega s (-s) = 0 := by
    rw [omega,Matrix.mulVec_neg,dotProduct_neg,←omega,omega_self,neg_zero]
  rw [h₁,h₂,add_neg_cancel,sub_zero,Complex.exp_add]
  have he : ((2*π*(-(-2/π * omega x s)):ℝ):ℂ) * I =
      2*I*(((2*omega x s:ℝ):ℂ)+(0:ℝ)) := by
    push_cast
    field_simp [Real.pi_ne_zero]
    ring
  rw [he]
  ring

#print axioms element_opposite
end Flandrin.Graph
