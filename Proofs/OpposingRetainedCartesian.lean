module
public import OpposingRetainedDyadic
public import OpposingGlobalPhysicalTubeDot

@[expose] public section
noncomputable section
namespace Wigner.Opposing.Tube
open MeasureTheory Set Flandrin
open scoped ComplexConjugate

/-- The fourth power of the actual Weyl prefactor. In four dimensions
the half powers cancel before any manipulation of the phase. -/
theorem retained_prefactor_four (b : ℝ) (s : ℂ) :
    Shear.prefactor b s ^ 4 = ((4*(Real.pi:ℂ)*(b:ℂ)*s)^2)⁻¹ := by
  unfold Shear.prefactor
  rw [div_pow,← Complex.cpow_nat_mul]
  norm_num
  have hπ := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  simp only [div_eq_mul_inv,mul_inv_rev,← inv_pow]
  field_simp
  ring

/-- The literal Cartesian tensor of the four one-dimensional kernels,
expressed using the inner product of the measured Euclidean model. -/
theorem retained_cartesian_tensor (b : ℝ) (s : ℂ) (t : ℝ) (x y : Fin 4 → ℝ) :
    ShearSchur.tensor 4 (Shear.kernel b s t) x y =
      ((4*(Real.pi:ℂ)*(b:ℂ)*s)^2)⁻¹ *
      Complex.exp (-coeffA b s t*((‖tubeCartesian x‖^2:ℝ):ℂ) -
        coeffB b s t*((‖tubeCartesian y‖^2:ℝ):ℂ) +
        coeffC b s t*(inner ℝ (tubeCartesian x) (tubeCartesian y):ℂ)) := by
  have hA : Shear.A b s t = coeffA b s t := by
    unfold Shear.A Shear.P Shear.u coeffA uMinus
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hB : Shear.B b s t = coeffB b s t := by
    unfold Shear.B Shear.P Shear.v coeffB uPlus
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  have hC : Shear.C b s t = coeffC b s t := by
    unfold Shear.C Shear.P Shear.u Shear.v coeffC uMinus uPlus
    push_cast
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  simp only [ShearSchur.tensor,Shear.kernel_exp,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin,retained_prefactor_four,← Complex.exp_sum,hA,hB,hC]
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
    tubeCartesian_inner,tubeCartesian_inner,tubeCartesian_inner]
  congr 2
  push_cast
  simp only [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Pair the angular factor with an arbitrary output. Only the input
is projected. This normalization uses probability measure. -/
theorem retained_spherical_pair (w : ℂ) (ℓ : ℕ) (f v : TubeAngularL2) :
    (∫ x, ∫ y, conj (v x) * Complex.exp (w*(inner ℝ (x:TubeE4) (y:TubeE4):ℂ)) *
        angularZonalProj ℓ f y ∂tubeSphereProb ∂tubeSphereProb) =
      angularExponentialEigenvalue ℓ w * inner ℂ v (angularZonalProj ℓ f) := by
  rw [← inner_smul_right,← angularExponentialOperator_projection,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [angularKernelOp_ae tubeSphereProb (angularExponentialKernel w)
    (angularZonalProj ℓ f)] with x hx
  rw [RCLike.inner_apply]
  change _ = angularKernelOp tubeSphereProb (angularExponentialKernel w)
    (angularZonalProj ℓ f) x * conj (v x)
  rw [hx,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  change _ = (angularZonalProj ℓ f y * Complex.exp (w*(inner ℝ (y:TubeE4) (x:TubeE4):ℂ))) *
    conj (v x)
  rw [real_inner_comm]
  ring

#print axioms retained_prefactor_four
#print axioms retained_cartesian_tensor
#print axioms retained_spherical_pair
end Wigner.Opposing.Tube
